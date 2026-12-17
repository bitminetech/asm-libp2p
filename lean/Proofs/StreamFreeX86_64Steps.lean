import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.StreamFreeX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.StreamFree.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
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

def effect (i : Fin 69) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp-24)).setRip (s.rip+4)
  | 1 => store s (s.regs.rsp) s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => callEffect (-73922) s
  | 4 => load s .rdi (s.regs.rsp) 4
  | 5 => load s .rsi (s.regs.rsp+8) 5
  | 6 => ((s.setFlags (Flags.add .q s.regs.rsi 8 s.flags)).setReg .q .rsi (s.regs.rsi+8)).setRip (s.rip+4)
  | 7 => callEffect (-110340) s
  | 8 => load s .rdi (s.regs.rsp) 4
  | 9 => load s .rsi (s.regs.rsp+8) 5
  | 10 => ((s.setFlags (Flags.add .q s.regs.rsi 16 s.flags)).setReg .q .rsi (s.regs.rsi+16)).setRip (s.rip+4)
  | 11 => callEffect (-110358) s
  | 12 => load s .rdi (s.regs.rsp) 4
  | 13 => load s .rsi (s.regs.rsp+8) 5
  | 14 => load s .rdx (s.regs.rsi) 3
  | 15 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 16 => load s .rcx (s.regs.rsi+64) 4
  | 17 => store s (s.regs.rdx+24) s.regs.rcx 4
  | 18 => load s .rcx (s.regs.rsi+72) 4
  | 19 => store s (s.regs.rdx+96) s.regs.rcx 4
  | 20 => load s .rcx (s.regs.rsi+80) 4
  | 21 => store s (s.regs.rdx+104) s.regs.rcx 4
  | 22 => load s .rcx (s.regs.rsi+88) 4
  | 23 => store s (s.regs.rdx) s.regs.rcx 3
  | 24 => load s .rdx (s.regs.rsi+40) 4
  | 25 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 26 => load s .rcx (s.regs.rsi+96) 4
  | 27 => store s (s.regs.rdx) s.regs.rcx 3
  | 28 => load s .rdx (s.regs.rsi+48) 4
  | 29 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 30 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+10) else s.setRip (s.rip+2)
  | 31 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 32 => load s .rcx (s.regs.rsi+104) 4
  | 33 => store s (s.regs.rdx) s.regs.rcx 3
  | 34 => load s .rdx (s.regs.rsi+32) 4
  | 35 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 36 => load s .rcx (s.regs.rsi+112) 4
  | 37 => ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx-1)).setRip (s.rip+4)
  | 38 => store s (s.regs.rdx+1528) s.regs.rcx 7
  | 39 => load s .r8 (s.regs.rsi+24) 4
  | 40 => (s.setReg .q .r9 (-1)).setRip (s.rip+7)
  | 41 => load s .rcx (s.regs.rsi+120) 4
  | 42 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r8 s.flags)).setRip (s.rip+3)
  | 43 => (s.setReg .q .rcx (if Cc.eval .e s.flags then s.regs.r9 else s.regs.rcx)).setRip (s.rip + 4)
  | 44 => store s (s.regs.rdx+1544) s.regs.rcx 7
  | 45 => load s .rcx (s.regs.rsi+128) 7
  | 46 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r8 s.flags)).setRip (s.rip+3)
  | 47 => (s.setReg .q .rcx (if Cc.eval .e s.flags then s.regs.r9 else s.regs.rcx)).setRip (s.rip + 4)
  | 48 => store s (s.regs.rdx+1464) s.regs.rcx 7
  | 49 => load s .rdx (s.regs.rsi+56) 4
  | 50 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 51 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+61) else s.setRip (s.rip+2)
  | 52 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 53 => load s .rcx (s.regs.rsi+136) 7
  | 54 => load s .rax (s.regs.rsi+152) 7
  | 55 => (s.setReg .q .r10 s.regs.rax).setRip (s.rip+3)
  | 56 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r10 &&& (-15)) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.r10 &&& (-15))).setRip (s.rip+4)
  | 57 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r8 s.flags)).setRip (s.rip+3)
  | 58 => (s.setReg .q .rcx (if Cc.eval .e s.flags then s.regs.r9 else s.regs.rcx)).setRip (s.rip + 4)
  | 59 => (s.setReg .q .rax (if Cc.eval .e s.flags then s.regs.r10 else s.regs.rax)).setRip (s.rip + 4)
  | 60 => store s (s.regs.rdx+80) s.regs.rcx 4
  | 61 => store s (s.regs.rdx+72) s.regs.rax 4
  | 62 => load s .rcx (s.regs.rsi+144) 7
  | 63 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r8 s.flags)).setRip (s.rip+3)
  | 64 => (s.setReg .q .rcx (if Cc.eval .e s.flags then s.regs.r9 else s.regs.rcx)).setRip (s.rip + 4)
  | 65 => store s (s.regs.rdx+88) s.regs.rcx 4
  | 66 => zero s .rax 2
  | 67 => ((s.setFlags (Flags.add .q s.regs.rsp 24 s.flags)).setReg .q .rsp (s.regs.rsp+24)).setRip (s.rip+4)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 20000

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
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709477699#64) = true) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.call (.rel (-73922#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446741173709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709441281#64) = true) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.call (.rel (-110340#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446741173709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.imm 16), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709441263#64) = true) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.call (.rel (-110358#64)), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect,  load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446741173709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 64}), 4⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 72}), 4⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 96}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 80}), 4⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 104}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 88}), 4⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 40}), 4⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 96}), 4⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 48}), 4⟩ s = _
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.jcc .e (10), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 104}), 4⟩ s = _
  solveStep running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 32}), 4⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 112}), 4⟩ s = _
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 1528}) (.reg .rcx), 7⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 120}), 4⟩ s = _
  solveStep running

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.cmov .e .q .rcx (.reg .r9), 4⟩ s = _
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 1544}) (.reg .rcx), 7⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 128}), 7⟩ s = _
  solveStep running

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.cmov .e .q .rcx (.reg .r9), 4⟩ s = _
  solveStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 1464}) (.reg .rcx), 7⟩ s = _
  solveStep running

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 56}), 4⟩ s = _
  solveStep running

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.jcc .e (61), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 136}), 7⟩ s = _
  solveStep running

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 152}), 7⟩ s = _
  solveStep running

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  change step ⟨.bin .and .q (.reg .r10) (.imm (-15)), 4⟩ s = _
  solveStep running

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.cmov .e .q .rcx (.reg .r9), 4⟩ s = _
  solveStep running

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  change step ⟨.cmov .e .q .rax (.reg .r10), 4⟩ s = _
  solveStep running

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 80}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[61]! s = effect 61 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 72}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect62 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[62]! s = effect 62 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 144}), 7⟩ s = _
  solveStep running

theorem instructionEffect63 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[63]! s = effect 63 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect64 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[64]! s = effect 64 s := by
  change step ⟨.cmov .e .q .rcx (.reg .r9), 4⟩ s = _
  solveStep running

theorem instructionEffect65 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[65]! s = effect 65 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect66 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[66]! s = effect 66 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect67 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[67]! s = effect 67 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect68 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[68]! s = effect 68 s := by
  have instr : instructions[68]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 69) (s : Cpu) (running : s.ms = none)
    (call3 : i.val = 3 → canonical (s.rip + 18446744073709477699#64) = true)
    (call7 : i.val = 7 → canonical (s.rip + 18446744073709441281#64) = true)
    (call11 : i.val = 11 → canonical (s.rip + 18446744073709441263#64) = true)
    (returning : i.val = 68 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 := (by decide : ∀ i : Fin 69, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68) i
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running (call3 (by decide))
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running (call7 (by decide))
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running
  · exact instructionEffect10 s running
  · exact instructionEffect11 s running (call11 (by decide))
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
  · exact instructionEffect43 s running
  · exact instructionEffect44 s running
  · exact instructionEffect45 s running
  · exact instructionEffect46 s running
  · exact instructionEffect47 s running
  · exact instructionEffect48 s running
  · exact instructionEffect49 s running
  · exact instructionEffect50 s running
  · exact instructionEffect51 s running
  · exact instructionEffect52 s running
  · exact instructionEffect53 s running
  · exact instructionEffect54 s running
  · exact instructionEffect55 s running
  · exact instructionEffect56 s running
  · exact instructionEffect57 s running
  · exact instructionEffect58 s running
  · exact instructionEffect59 s running
  · exact instructionEffect60 s running
  · exact instructionEffect61 s running
  · exact instructionEffect62 s running
  · exact instructionEffect63 s running
  · exact instructionEffect64 s running
  · exact instructionEffect65 s running
  · exact instructionEffect66 s running
  · exact instructionEffect67 s running
  · exact instructionEffect68 s running (returning (by decide))

end Libp2p.StreamFree.X86_64
