import Proofs.VarintGetX86_64Payload
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.MsTakeX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.MsTake.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def jump45 (s : Cpu) := s.setRipChecked (s.rip+2+(-45))

def effect (i : Fin 62) (s : Cpu) : Cpu :=
  if i.val = 28 then jump45 s else match i.val with
  | 0 => load s .rax (s.regs.rdx+8) 4
  | 1 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.rax s.flags)).setReg .q .rsi (s.regs.rsi+s.regs.rax)).setRip (s.rip+3)
  | 2 => load s .r9 (s.regs.rdi+8) 4
  | 3 => zero s .r8 3
  | 4 => (s.setFlags (Flags.sub .q s.regs.r8 (s.mem.readSize .q (s.regs.rdx+16)) s.flags)).setRip (s.rip+4)
  | 5 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+170) else s.setRip (s.rip+6)
  | 6 => (s.setFlags (Flags.sub .q s.regs.r9 (s.mem.readSize .q (s.regs.rdx)) s.flags)).setRip (s.rip+3)
  | 7 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+165) else s.setRip (s.rip+6)
  | 8 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rsi+s.regs.r8)))).setRip (s.rip+5)
  | 9 => ({s with mem := s.mem.writeSize .b (s.regs.rdi+s.regs.r9+24) (Value.trunc .b s.regs.rax)} : Cpu).setRip (s.rip+5)
  | 10 => ((s.setFlags (Flags.add .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8+1)).setRip (s.rip+4)
  | 11 => ((s.setFlags (Flags.add .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9+1)).setRip (s.rip+4)
  | 12 => store s (s.regs.rdi+8) s.regs.r9 4
  | 13 => zero s .r10 3
  | 14 => zero s .rcx 2
  | 15 => zero s .r11 3
  | 16 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.r9 s.flags)).setRip (s.rip+3)
  | 17 => branch s .ae 18446744073709551562
  | 18 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rdi+s.regs.r10+24)))).setRip (s.rip+6)
  | 19 => ((s.setFlags (Flags.add .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10+1)).setRip (s.rip+4)
  | 20 => (s.setFlags (Flags.sub .q s.regs.r10 10 s.flags)).setRip (s.rip+4)
  | 21 => branch s .e 32
  | 22 => (s.setFlags (Flags.sub .q s.regs.rax 128 s.flags)).setRip (s.rip+6)
  | 23 => branch s .b 16
  | 24 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 127) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 127)).setRip (s.rip+4)
  | 25 => VarintGet.X86_64.shifted s (VarintGet.X86_64.shiftAmount s)
  | 26 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.rax s.flags)).setReg .q .r11 (s.regs.r11+s.regs.rax)).setRip (s.rip+3)
  | 27 => ((s.setFlags (Flags.add .q s.regs.rcx 7 s.flags)).setReg .q .rcx (s.regs.rcx+7)).setRip (s.rip+4)
  | 29 => VarintGet.X86_64.shifted s (VarintGet.X86_64.shiftAmount s)
  | 30 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.rax s.flags)).setReg .q .r11 (s.regs.r11+s.regs.rax)).setRip (s.rip+3)
  | 31 => s.setRipChecked (s.rip+2+27)
  | 32 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 33 => branch s .e 22
  | 34 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& 254) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax &&& 254)).setRip (s.rip+6)
  | 35 => (s.setFlags (Flags.sub .q s.regs.rax 128 s.flags)).setRip (s.rip+6)
  | 36 => branch s .ne 63
  | 37 => (s.setFlags (Flags.sub .q s.regs.r9 10 s.flags)).setRip (s.rip+4)
  | 38 => branch s .e 18446744073709551489
  | 39 => s.setRipChecked (s.rip+2+55)
  | 40 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r11 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 41 => branch s .e 50
  | 42 => load s .rax (s.regs.rdx) 3
  | 43 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setReg .q .rax (s.regs.rax-s.regs.r10)).setRip (s.rip+3)
  | 44 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r11 s.flags)).setRip (s.rip+3)
  | 45 => branch s .b 39
  | 46 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.r10 s.flags)).setReg .q .r11 (s.regs.r11+s.regs.r10)).setRip (s.rip+3)
  | 47 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.r11 s.flags)).setRip (s.rip+3)
  | 48 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+(-157)) else s.setRip (s.rip+6)
  | 49 => store s (s.regs.rdi+16) s.regs.r10 4
  | 50 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rdi+s.regs.r9+23)))).setRip (s.rip+6)
  | 51 => (s.setFlags (Flags.sub .q s.regs.rax 10 s.flags)).setRip (s.rip+4)
  | 52 => branch s .ne 11
  | 53 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | 54 => s.setRipChecked (s.rip+2+9)
  | 55 => zero s .rax 2
  | 56 => s.setRipChecked (s.rip+2+5)
  | 57 => (s.setReg .d .rax 2).setRip (s.rip+5)
  | 58 => store s (s.regs.rdx+24) s.regs.r8 4
  | 59 => store s (s.regs.rdx+32) s.regs.rax 4
  | 60 => zero s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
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
    Regs.get, effect, load, store,  zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdx, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.jcc .ae (170), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdx}), 3⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.jcc .ae (165), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .r8}), 5⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .b (.mem {base := some .rdi, index := some .r9, disp := 24}) (.reg .rax), 5⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .r9), 4⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.jcc .ae (-54), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, index := some .r10, disp := 24}), 6⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.bin .add .q (.reg .r10) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 10), 4⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.jcc .e (32), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.jcc .b (16), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 127), 4⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.shift .shl .q (.reg .rax) .cl, 3⟩ s = _
  exact VarintGet.X86_64.shift_rax s running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.imm 7), 4⟩ s = _
  solveStep running

private theorem jumpOp28 : instructions[28]! = ⟨.jmp (.rel (-45)), 2⟩ := by decide +kernel

private theorem jumpEffect28 (s : Cpu) : effect 28 s = jump45 s := by simp [effect]

private theorem shortJump28 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-45)), 2⟩ s = jump45 s := by
  exact VarintGet.X86_64.jump_relative s (-45) 2 running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  rw [jumpOp28,jumpEffect28]
  exact shortJump28 s running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.shift .shl .q (.reg .rax) .cl, 3⟩ s = _
  exact VarintGet.X86_64.shift_rax s running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.jmp (.rel (27)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.jcc .e (22), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 254), 6⟩ s = _
  solveStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 128), 6⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.jcc .ne (63), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.imm 10), 4⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.jcc .e (-127), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.jmp (.rel (55)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.jcc .e (50), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩ s = _
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.jcc .b (39), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.reg .r11), 3⟩ s = _
  solveStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.jcc .b (-157), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r10), 4⟩ s = _
  solveStep running

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, index := some .r9, disp := 23}), 6⟩ s = _
  solveStep running

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩ s = _
  solveStep running

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.jcc .ne (11), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = _
  solveStep running

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.jmp (.rel (9)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  change step ⟨.jmp (.rel (5)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = _
  solveStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .r8), 4⟩ s = _
  solveStep running

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  change step ⟨.mov .q (.mem {base := some .rdx, disp := 32}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[61]! s = effect 61 s := by
  have instr : instructions[61]! = ⟨.ret, 1⟩ := rfl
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

end Libp2p.MsTake.X86_64
