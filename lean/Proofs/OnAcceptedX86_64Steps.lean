import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnAcceptedX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.OnAccepted.X86_64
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

def effect (i : Fin 65) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4)
  | 1 => store s (s.regs.rsp) s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+16) s.regs.rdx 5
  | 4 => load s .rax (s.regs.rcx) 3
  | 5 => store s (s.regs.rsp+32) 0 9
  | 6 => store s (s.regs.rsp+40) s.regs.rax 5
  | 7 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
  | 8 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 9 => callEffect (13438) s
  | 10 => load s .rdi (s.regs.rsp) 4
  | 11 => load s .rsi (s.regs.rsp+8) 5
  | 12 => load s .rdx (s.regs.rsp+16) 5
  | 13 => load s .rcx (s.regs.rsp+48) 5
  | 14 => load s .r8 (s.regs.rdx+16) 4
  | 15 => (s.setReg .q .r9 (s.regs.r8+24)).setRip (s.rip+4)
  | 16 => load s .r10 (s.regs.rdx) 3
  | 17 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.r9 s.flags)).setReg .q .r10 (s.regs.r10-s.regs.r9)).setRip (s.rip+3)
  | 18 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rdx s.flags)).setReg .q .r9 (s.regs.r9+s.regs.rdx)).setRip (s.rip+3)
  | 19 => load s .r11 (s.regs.rsi+16) 4
  | 20 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 21 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+42) else s.setRip (s.rip+2)
  | 22 => (s.setFlags (Flags.sub .q s.regs.r10 24 s.flags)).setRip (s.rip+4)
  | 23 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+176) else s.setRip (s.rip+6)
  | 24 => store s (s.regs.r9) 24 7
  | 25 => store s (s.regs.r9+8) 3 8
  | 26 => store s (s.regs.r9+16) s.regs.r11 4
  | 27 => ((s.setFlags (Flags.add .q s.regs.r8 24 s.flags)).setReg .q .r8 (s.regs.r8+24)).setRip (s.rip+4)
  | 28 => store s (s.regs.rdx+16) s.regs.r8 4
  | 29 => s.setRipChecked (s.rip+5+144)
  | 30 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx (s.regs.rcx+s.regs.rdi)).setRip (s.rip+3)
  | 31 => load s .rax (s.regs.rsi+24) 4
  | 32 => store s (s.regs.rcx+32) s.regs.rax 4
  | 33 => load s .rax (s.regs.rsi+32) 4
  | 34 => store s (s.regs.rcx+40) s.regs.rax 4
  | 35 => load s .rax (s.regs.rsi+40) 4
  | 36 => store s (s.regs.rcx+48) s.regs.rax 4
  | 37 => load s .rax (s.regs.rsi+48) 4
  | 38 => store s (s.regs.rcx+56) s.regs.rax 4
  | 39 => load s .rsi (s.regs.rcx) 3
  | 40 => (s.setReg .q .rax 8589934592).setRip (s.rip+10)
  | 41 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.rsi s.flags)).setReg .q .rax (s.regs.rax+s.regs.rsi)).setRip (s.rip+3)
  | 42 => store s (s.regs.rcx) s.regs.rax 3
  | 43 => (s.setFlags (Flags.sub .q s.regs.r10 32 s.flags)).setRip (s.rip+4)
  | 44 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+74) else s.setRip (s.rip+2)
  | 45 => load s .rcx (s.regs.rsp+48) 5
  | 46 => ((s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rdi+1296)) s.flags)).setReg .q .rcx (s.regs.rcx-(s.mem.readSize .q (s.regs.rdi+1296)))).setRip (s.rip+7)
  | 47 => (s.setReg .q .rax 7280992178).setRip (s.rip+10)
  | 48 => multiplied s .rcx s.regs.rcx s.regs.rax 4
  | 49 => shift s .shl .rcx 27 (s.regs.rcx <<< (27 : Nat))
  | 50 => shift s .shr .rcx 32 (s.regs.rcx >>> (32 : Nat))
  | 51 => shift s .shl .rsi 32 (s.regs.rsi <<< (32 : Nat))
  | 52 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags)).setReg .q .rcx (s.regs.rcx ||| s.regs.rsi)).setRip (s.rip+3)
  | 53 => store s (s.regs.r9) 32 7
  | 54 => store s (s.regs.r9+8) 2 8
  | 55 => store s (s.regs.r9+16) s.regs.r11 4
  | 56 => store s (s.regs.r9+24) s.regs.rcx 4
  | 57 => ((s.setFlags (Flags.add .q s.regs.r8 32 s.flags)).setReg .q .r8 (s.regs.r8+32)).setRip (s.rip+4)
  | 58 => store s (s.regs.rdx+16) s.regs.r8 4
  | 59 => s.setRipChecked (s.rip+2+10)
  | 60 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 61 => callEffect (-62681) s
  | 62 => zero s .rax 2
  | 63 => ((s.setFlags (Flags.add .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp+72)).setRip (s.rip+4)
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
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 13443#64) = true) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.call (.rel (13438#64)), 5⟩ := rfl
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
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.lea .q .r9 {base := some .r8, disp := 24}, 4⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rdx}), 3⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.bin .add .q (.reg .r9) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.jcc .ne 42, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.jcc .b 176, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.mov .q (.mem {base := some .r9}) (.imm 24), 7⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 3), 8⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .r11), 4⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.bin .add .q (.reg .r8) (.imm 24), 4⟩ s = _
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .r8), 4⟩ s = _
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.jmp (.rel (144)), 5⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.mov .q (.mem {base := some .rcx, disp := 32}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 32}), 4⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.mov .q (.mem {base := some .rcx, disp := 40}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 40}), 4⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 48}), 4⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rcx}), 3⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 8589934592), 10⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.bin .add .q (.reg .rax) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 32), 4⟩ s = _
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.jcc .b 74, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ s = _
  solveStep running

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 1296}), 7⟩ s = _
  solveStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 7280992178), 10⟩ s = _
  solveStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.imulr .q .rcx (.reg .rax) none, 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.getReg,
    Regs.get, imul_low, multiplied, effect]

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.shift .shl .q (.reg .rcx) (.imm8 27), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.shift .shr .q (.reg .rcx) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.shift .shl .q (.reg .rsi) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.mov .q (.mem {base := some .r9}) (.imm 32), 7⟩ s = _
  solveStep running

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 2), 8⟩ s = _
  solveStep running

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .r11), 4⟩ s = _
  solveStep running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  change step ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.bin .add .q (.reg .r8) (.imm 32), 4⟩ s = _
  solveStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.reg .r8), 4⟩ s = _
  solveStep running

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  change step ⟨.jmp (.rel (10)), 2⟩ s = _
  solveStep running

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  change step ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ s = _
  solveStep running

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709488940#64) = true) :
    X86.step instructions[61]! s = effect 61 s := by
  have instr : instructions[61]! = ⟨.call (.rel (-62681#64)), 5⟩ := rfl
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

theorem instructionEffect62 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[62]! s = effect 62 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect63 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[63]! s = effect 63 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s = _
  solveStep running

theorem instructionEffect64 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[64]! s = effect 64 s := by
  have instr : instructions[64]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 65) (s : Cpu) (running : s.ms = none)
    (call9 : i.val = 9 → canonical (s.rip + 13443#64) = true)
    (call61 : i.val = 61 → canonical (s.rip + 18446744073709488940#64) = true)
    (returning : i.val = 64 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 := (by decide : ∀ i : Fin 65, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64) i
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running (call9 (by decide))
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
  · exact instructionEffect61 s running (call61 (by decide))
  · exact instructionEffect62 s running
  · exact instructionEffect63 s running
  · exact instructionEffect64 s running (returning (by decide))

end Libp2p.OnAccepted.X86_64
