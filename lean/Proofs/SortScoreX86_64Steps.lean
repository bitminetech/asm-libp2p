import Proofs.HandleX86_64Steps
import Proofs.VarintGetX86_64Payload
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.SortScoreX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.SortScore.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def previous (s : Cpu) := (s.setReg .q .rax (s.regs.r8+(-1))).setRip (s.rip+4)

def back (s : Cpu) := s.setRipChecked (s.rip+5+18446744073709551476)

def restart (s : Cpu) := s.setRipChecked (s.rip+5+18446744073709551350)

def effect (i : Fin 62) (s : Cpu) : Cpu :=
  if i.val = 56 then back s else if i.val = 59 then restart s else match i.val with
  | 0 => load s .rsi (s.regs.rsi) 3
  | 1 => (s.setReg .d .rcx 1).setRip (s.rip+5)
  | 2 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.rsi s.flags)).setRip (s.rip+3)
  | 3 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+257) else s.setRip (s.rip+6)
  | 4 => (s.setReg .d .r9 (s.mem.readSize .d (s.regs.rdi + s.regs.rcx * 4))).setRip (s.rip+4)
  | 5 => ShellSize.X86_64.multiplied s .r10 s.regs.r9 184 7
  | 6 => ((s.setFlags (Flags.add .q s.regs.r10 s.regs.rdx s.flags)).setReg .q .r10 (s.regs.r10+s.regs.rdx)).setRip (s.rip+3)
  | 7 => load s .r10 (s.regs.r10+160) 7
  | 8 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 9 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)
  | 10 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+28) else s.setRip (s.rip+2)
  | 11 => (s.setReg .q .rax 18442240474082181120).setRip (s.rip+10)
  | 12 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setRip (s.rip+3)
  | 13 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+43) else s.setRip (s.rip+2)
  | 14 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 15 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r10)).setRip (s.rip+3)
  | 16 => (s.setReg .q .r10 s.regs.rax).setRip (s.rip+3)
  | 17 => s.setRipChecked (s.rip+2+37)
  | 18 => (s.setReg .q .rax 9218868437227405312).setRip (s.rip+10)
  | 19 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setRip (s.rip+3)
  | 20 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+15) else s.setRip (s.rip+2)
  | 21 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 22 => ((s.setFlags (Flags.add .q s.regs.r10 s.regs.rax s.flags)).setReg .q .r10 (s.regs.r10+s.regs.rax)).setRip (s.rip+3)
  | 23 => s.setRipChecked (s.rip+2+7)
  | 24 => (s.setReg .q .r10 18446744073709551615).setRip (s.rip+7)
  | 25 => (s.setReg .q .r8 s.regs.rcx).setRip (s.rip+3)
  | 26 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 27 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+6+130) else s.setRip (s.rip+6)
  | 28 => previous s
  | 29 => (s.setReg .d .r11 (s.mem.readSize .d (s.regs.rdi + s.regs.rax * 4))).setRip (s.rip+4)
  | 30 => ShellSize.X86_64.multiplied s .r11 s.regs.r11 184 7
  | 31 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.rdx s.flags)).setReg .q .r11 (s.regs.r11+s.regs.rdx)).setRip (s.rip+3)
  | 32 => load s .r11 (s.regs.r11+160) 7
  | 33 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 34 => (s.setFlags (Flags.sub .q s.regs.r11 s.regs.rax s.flags)).setRip (s.rip+3)
  | 35 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+28) else s.setRip (s.rip+2)
  | 36 => (s.setReg .q .rax 18442240474082181120).setRip (s.rip+10)
  | 37 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 38 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+43) else s.setRip (s.rip+2)
  | 39 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 40 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r11)).setRip (s.rip+3)
  | 41 => (s.setReg .q .r11 s.regs.rax).setRip (s.rip+3)
  | 42 => s.setRipChecked (s.rip+2+37)
  | 43 => (s.setReg .q .rax 9218868437227405312).setRip (s.rip+10)
  | 44 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 45 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+15) else s.setRip (s.rip+2)
  | 46 => (s.setReg .q .rax 9223372036854775808).setRip (s.rip+10)
  | 47 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.rax s.flags)).setReg .q .r11 (s.regs.r11+s.regs.rax)).setRip (s.rip+3)
  | 48 => s.setRipChecked (s.rip+2+7)
  | 49 => (s.setReg .q .r11 0).setRip (s.rip+7)
  | 50 => (s.setFlags (Flags.sub .q s.regs.r11 s.regs.r10 s.flags)).setRip (s.rip+3)
  | 51 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+2+20) else s.setRip (s.rip+2)
  | 52 => previous s
  | 53 => (s.setReg .d .r11 (s.mem.readSize .d (s.regs.rdi + s.regs.rax * 4))).setRip (s.rip+4)
  | 54 => ({s with mem := s.mem.writeSize .d (s.regs.rdi + s.regs.r8 * 4) (Value.trunc .d s.regs.r11)} : Cpu).setRip (s.rip+4)
  | 55 => (s.setReg .q .r8 s.regs.rax).setRip (s.rip+3)
  | 57 => ({s with mem := s.mem.writeSize .d (s.regs.rdi + s.regs.r8 * 4) (Value.trunc .d s.regs.r9)} : Cpu).setRip (s.rip+4)
  | 58 => ((s.setFlags (Flags.add .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx+1)).setRip (s.rip+4)
  | 60 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 61 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | _ => s

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

@[local simp] theorem num0 : (0 : Fin 62).val = 0 := rfl
@[local simp] theorem num1 : (1 : Fin 62).val = 1 := rfl
@[local simp] theorem num2 : (2 : Fin 62).val = 2 := rfl
@[local simp] theorem num3 : (3 : Fin 62).val = 3 := rfl
@[local simp] theorem num4 : (4 : Fin 62).val = 4 := rfl
@[local simp] theorem num5 : (5 : Fin 62).val = 5 := rfl
@[local simp] theorem num6 : (6 : Fin 62).val = 6 := rfl
@[local simp] theorem num7 : (7 : Fin 62).val = 7 := rfl
@[local simp] theorem num8 : (8 : Fin 62).val = 8 := rfl
@[local simp] theorem num9 : (9 : Fin 62).val = 9 := rfl
@[local simp] theorem num10 : (10 : Fin 62).val = 10 := rfl
@[local simp] theorem num11 : (11 : Fin 62).val = 11 := rfl
@[local simp] theorem num12 : (12 : Fin 62).val = 12 := rfl
@[local simp] theorem num13 : (13 : Fin 62).val = 13 := rfl
@[local simp] theorem num14 : (14 : Fin 62).val = 14 := rfl
@[local simp] theorem num15 : (15 : Fin 62).val = 15 := rfl
@[local simp] theorem num16 : (16 : Fin 62).val = 16 := rfl
@[local simp] theorem num17 : (17 : Fin 62).val = 17 := rfl
@[local simp] theorem num18 : (18 : Fin 62).val = 18 := rfl
@[local simp] theorem num19 : (19 : Fin 62).val = 19 := rfl
@[local simp] theorem num20 : (20 : Fin 62).val = 20 := rfl
@[local simp] theorem num21 : (21 : Fin 62).val = 21 := rfl
@[local simp] theorem num22 : (22 : Fin 62).val = 22 := rfl
@[local simp] theorem num23 : (23 : Fin 62).val = 23 := rfl
@[local simp] theorem num24 : (24 : Fin 62).val = 24 := rfl
@[local simp] theorem num25 : (25 : Fin 62).val = 25 := rfl
@[local simp] theorem num26 : (26 : Fin 62).val = 26 := rfl
@[local simp] theorem num27 : (27 : Fin 62).val = 27 := rfl
@[local simp] theorem num28 : (28 : Fin 62).val = 28 := rfl
@[local simp] theorem num29 : (29 : Fin 62).val = 29 := rfl
@[local simp] theorem num30 : (30 : Fin 62).val = 30 := rfl
@[local simp] theorem num31 : (31 : Fin 62).val = 31 := rfl
@[local simp] theorem num32 : (32 : Fin 62).val = 32 := rfl
@[local simp] theorem num33 : (33 : Fin 62).val = 33 := rfl
@[local simp] theorem num34 : (34 : Fin 62).val = 34 := rfl
@[local simp] theorem num35 : (35 : Fin 62).val = 35 := rfl
@[local simp] theorem num36 : (36 : Fin 62).val = 36 := rfl
@[local simp] theorem num37 : (37 : Fin 62).val = 37 := rfl
@[local simp] theorem num38 : (38 : Fin 62).val = 38 := rfl
@[local simp] theorem num39 : (39 : Fin 62).val = 39 := rfl
@[local simp] theorem num40 : (40 : Fin 62).val = 40 := rfl
@[local simp] theorem num41 : (41 : Fin 62).val = 41 := rfl
@[local simp] theorem num42 : (42 : Fin 62).val = 42 := rfl
@[local simp] theorem num43 : (43 : Fin 62).val = 43 := rfl
@[local simp] theorem num44 : (44 : Fin 62).val = 44 := rfl
@[local simp] theorem num45 : (45 : Fin 62).val = 45 := rfl
@[local simp] theorem num46 : (46 : Fin 62).val = 46 := rfl
@[local simp] theorem num47 : (47 : Fin 62).val = 47 := rfl
@[local simp] theorem num48 : (48 : Fin 62).val = 48 := rfl
@[local simp] theorem num49 : (49 : Fin 62).val = 49 := rfl
@[local simp] theorem num50 : (50 : Fin 62).val = 50 := rfl
@[local simp] theorem num51 : (51 : Fin 62).val = 51 := rfl
@[local simp] theorem num52 : (52 : Fin 62).val = 52 := rfl
@[local simp] theorem num53 : (53 : Fin 62).val = 53 := rfl
@[local simp] theorem num54 : (54 : Fin 62).val = 54 := rfl
@[local simp] theorem num55 : (55 : Fin 62).val = 55 := rfl
@[local simp] theorem num56 : (56 : Fin 62).val = 56 := rfl
@[local simp] theorem num57 : (57 : Fin 62).val = 57 := rfl
@[local simp] theorem num58 : (58 : Fin 62).val = 58 := rfl
@[local simp] theorem num59 : (59 : Fin 62).val = 59 := rfl
@[local simp] theorem num60 : (60 : Fin 62).val = 60 := rfl
@[local simp] theorem num61 : (61 : Fin 62).val = 61 := rfl
private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, previous, load, store,  zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.jcc .ae (257), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.mov .d (.reg .r9) (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 4⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.imulr .q .r10 (.reg .r9) (some 184), 7⟩ s = _
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Regs.get, show imulrEncodable .q = true by decide, ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, effect]

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .add .q (.reg .r10) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .r10, disp := 160}), 7⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.jcc .b (28), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-4503599627370496)), 10⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.jcc .b (43), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.jmp (.rel (37)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 9218868437227405312), 10⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.jcc .b (15), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .add .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.jmp (.rel (7)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.jcc .e (130), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

private theorem op28 : instructions[28]! = ⟨.lea .q .rax {base := some .r8, disp := -1}, 4⟩ := by decide +kernel
private theorem eff28 (s : Cpu) : effect 28 s = previous s := by simp [effect]

private theorem run28 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.lea .q .rax {base := some .r8, disp := -1}, 4⟩ s = previous s := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, previous, Ea.addr, Ea.offset, Regs.get]

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  rw [op28,eff28]
  exact run28 s running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.mov .d (.reg .r11) (.mem {base := some .rdi, index := some .rax, scale := .s4}), 4⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.imulr .q .r11 (.reg .r11) (some 184), 7⟩ s = _
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Regs.get, show imulrEncodable .q = true by decide, ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, effect]

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.bin .add .q (.reg .r11) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .r11, disp := 160}), 7⟩ s = _
  solveStep running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.jcc .b (28), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-4503599627370496)), 10⟩ s = _
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.jcc .b (43), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.jmp (.rel (37)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 9218868437227405312), 10⟩ s = _
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.jcc .b (15), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.jmp (.rel (7)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.mov .q (.reg .r11) (.imm 0), 7⟩ s = _
  solveStep running

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.jcc .ae (20), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

private theorem op52 : instructions[52]! = ⟨.lea .q .rax {base := some .r8, disp := -1}, 4⟩ := by decide +kernel
private theorem eff52 (s : Cpu) : effect 52 s = previous s := by simp [effect]

private theorem run52 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.lea .q .rax {base := some .r8, disp := -1}, 4⟩ s = previous s := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, previous, Ea.addr, Ea.offset, Regs.get]

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  rw [op52,eff52]
  exact run52 s running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.mov .d (.reg .r11) (.mem {base := some .rdi, index := some .rax, scale := .s4}), 4⟩ s = _
  solveStep running

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.reg .r11), 4⟩ s = _
  solveStep running

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ s = _
  solveStep running

private theorem op56 : instructions[56]! = ⟨.jmp (.rel (-140)), 5⟩ := by decide +kernel
private theorem eff56 (s : Cpu) : effect 56 s = back s := by simp [effect]

private theorem run56 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-140)), 5⟩ s = back s := by
  exact VarintGet.X86_64.jump_relative s (-140) 5 running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  rw [op56,eff56]
  exact run56 s running

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.reg .r9), 4⟩ s = _
  solveStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ s = _
  solveStep running

private theorem op59 : instructions[59]! = ⟨.jmp (.rel (-266)), 5⟩ := by decide +kernel
private theorem eff59 (s : Cpu) : effect 59 s = restart s := by simp [effect]

private theorem run59 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-266)), 5⟩ s = restart s := by
  exact VarintGet.X86_64.jump_relative s (-266) 5 running

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  rw [op59,eff59]
  exact run59 s running

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = _
  solveStep running

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[61]! s = effect 61 s := by
  have instr : instructions[61]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, previous, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect (i : Fin 62) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 61 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect61 s running (returning rfl)

end Libp2p.SortScore.X86_64
