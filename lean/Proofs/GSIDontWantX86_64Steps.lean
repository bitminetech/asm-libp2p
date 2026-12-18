import Proofs.VarintGetX86_64Terminal
import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSIDontWantX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSIDontWant.X86_64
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

@[simp] theorem fin0 : (0 : Fin 54).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 54).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 54).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 54).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 54).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 54).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 54).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 54).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 54).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 54).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 54).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 54).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 54).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 54).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 54).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 54).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 54).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 54).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 54).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 54).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 54).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 54).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 54).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 54).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 54).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 54).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 54).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 54).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 54).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 54).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 54).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 54).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 54).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 54).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 54).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 54).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 54).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 54).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 54).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 54).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 54).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 54).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 54).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 54).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 54).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 54).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 54).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 54).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 54).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 54).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 54).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 54).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 54).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 54).val = 53 := rfl

def jumpBack (s : Cpu) := s.setRipChecked (s.rip+5+18446744073709551458)

def effect (i : Fin 54) (s : Cpu) : Cpu :=
  if i.val = 50 then jumpBack s else match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4)
  | 1 => store s (s.regs.rsp) s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => load s .rax (s.regs.rdi+1168) 7
  | 4 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 5 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+185) else s.setRip (s.rip+6)
  | 6 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rsi)) s.regs.rax s.flags)).setRip (s.rip+3)
  | 7 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+176) else s.setRip (s.rip+6)
  | 8 => load s .rdx (s.regs.rdi+1336) 7
  | 9 => load s .rcx (s.regs.rdi+1328) 7
  | 10 => load s .r8 (s.regs.rsi+16) 4
  | 11 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 12 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+149) else s.setRip (s.rip+6)
  | 13 => (s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi+8)) s.flags)).setRip (s.rip+4)
  | 14 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+123) else s.setRip (s.rip+2)
  | 15 => (s.setReg .q .r9 (s.regs.rdi+s.regs.rcx)).setRip (s.rip+4)
  | 16 => load s .rax (s.regs.r9) 3
  | 17 => shift s .shr .rax 32 (s.regs.rax >>> (32 : Nat))
  | 18 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 19 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+106) else s.setRip (s.rip+2)
  | 20 => load s .r10 (s.regs.r9+72) 4
  | 21 => (s.setReg .q .rax s.regs.r10).setRip (s.rip+3)
  | 22 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 10) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 10)).setRip (s.rip+4)
  | 23 => (s.setFlags (Flags.sub .q s.regs.rax 10 s.flags)).setRip (s.rip+4)
  | 24 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+89) else s.setRip (s.rip+2)
  | 25 => (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.r9+80)) (-1) s.flags)).setRip (s.rip+5)
  | 26 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+82) else s.setRip (s.rip+2)
  | 27 => load s .r11 (s.regs.rdi+s.regs.r8) 4
  | 28 => (s.setReg .q .rax s.regs.r11).setRip (s.rip+3)
  | 29 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 3) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 3)).setRip (s.rip+4)
  | 30 => (s.setFlags (Flags.sub .q s.regs.rax 3 s.flags)).setRip (s.rip+4)
  | 31 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+65) else s.setRip (s.rip+2)
  | 32 => shift s .shr .r10 2 (s.regs.r10 >>> (2 : Nat))
  | 33 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r10 &&& s.regs.r11) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.r10 &&& s.regs.r11)).setRip (s.rip+3)
  | 34 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r10 &&& (s.mem.readSize .q (s.regs.rsi+32))) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.r10 &&& (s.mem.readSize .q (s.regs.rsi+32)))).setRip (s.rip+4)
  | 35 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+52) else s.setRip (s.rip+2)
  | 36 => store s (s.regs.rsp+16) s.regs.rdx 5
  | 37 => store s (s.regs.rsp+24) s.regs.rcx 5
  | 38 => store s (s.regs.rsp+32) s.regs.r8 5
  | 39 => ((s.setFlags (Flags.add .q s.regs.rsi 48 s.flags)).setReg .q .rsi (s.regs.rsi+48)).setRip (s.rip+4)
  | 40 => store s (s.regs.rsi+40) s.regs.rcx 4
  | 41 => callEffect (-73850) s
  | 42 => load s .rdi (s.regs.rsp) 4
  | 43 => load s .rsi (s.regs.rsp+8) 5
  | 44 => load s .rdx (s.regs.rsp+16) 5
  | 45 => load s .rcx (s.regs.rsp+24) 5
  | 46 => load s .r8 (s.regs.rsp+32) 5
  | 47 => ((s.setFlags (Flags.add .q s.regs.r8 (s.mem.readSize .q (s.regs.rsi+24)) s.flags)).setReg .q .r8 (s.regs.r8+(s.mem.readSize .q (s.regs.rsi+24)))).setRip (s.rip+4)
  | 48 => ((s.setFlags (Flags.add .q s.regs.rcx 184 s.flags)).setReg .q .rcx (s.regs.rcx+184)).setRip (s.rip+7)
  | 49 => ((s.setFlags (Flags.sub .q s.regs.rdx 1 s.flags)).setReg .q .rdx (s.regs.rdx-1)).setRip (s.rip+4)
  | 51 => zero s .rax 2
  | 52 => ((s.setFlags (Flags.add .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp+72)).setRip (s.rip+4)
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
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1168}), 7⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.jcc .e 185, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .cmp .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.jcc .b 176, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 1336}), 7⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 1328}), 7⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.jcc .e 149, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.jcc .e 123, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.lea .q .r9 {base := some .rdi, index := some .rcx}, 4⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .r9}), 3⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.jcc .ne 106, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .r9, disp := 72}), 4⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 10), 4⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.jcc .ne 89, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.bin .cmp .q (.mem {base := some .r9, disp := 80}) (.imm (-1)), 5⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.jcc .e 82, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, index := some .r8}), 4⟩ s = _
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 3), 4⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩ s = _
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.jcc .ne 65, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.shift .shr .q (.reg .r10) (.imm8 2), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.bin .and .q (.reg .r10) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.bin .and .q (.reg .r10) (.mem {base := some .rsi, disp := 32}), 4⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.jcc .ne 52, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ s = _
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r8), 5⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.imm 48), 4⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rcx), 4⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + 18446744073709477771#64) = true) :
    X86.step instructions[41]! s = effect 41 s := by
  have instr : instructions[41]! = ⟨.call (.rel (-73850#64)), 5⟩ := rfl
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

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = _
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩ s = _
  solveStep running

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 32}), 5⟩ s = _
  solveStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.imm 184), 7⟩ s = _
  solveStep running

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩ s = _
  solveStep running

private theorem backOp : instructions[50]! = ⟨.jmp (.rel (-158)), 5⟩ := by decide +kernel

private theorem backEffect (s : Cpu) :
    effect 50 s = jumpBack s := by simp [effect]

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  rw [backOp,backEffect]
  exact VarintGet.X86_64.jump_relative s (-158) 5 running

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s = _
  solveStep running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[53]! s = effect 53 s := by
  have instr : instructions[53]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 54) (s : Cpu) (running : s.ms = none)
    (call41 : i.val = 41 → canonical (s.rip + 18446744073709477771#64) = true)
    (returning : i.val = 53 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 := (by decide : ∀ i : Fin 54, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53) i
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect41 s running (call41 (by decide))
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
  · exact instructionEffect53 s running (returning (by decide))

end Libp2p.GSIDontWant.X86_64
