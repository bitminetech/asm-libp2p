import Models.PeerEvictX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.PeerEvict.X86_64
open X86
set_option linter.unusedSimpArgs false

def callDelta : Val := 87

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def back : Val := -48

def effectWith (delta : Val) (i : Fin 29) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 8 s.flags)).setReg .q .rsp (p - 8)).setRip (s.rip + 4)
  | 1 => load s .r8 (s.regs.rdi + 8) 4
  | 2 => (s.setReg .d .r9 0).setRip (s.rip + 6)
  | 3 => (s.setReg .q .r10 (-1)).setRip (s.rip + 7)
  | 4 => cmp s .q s.regs.r8 0 4
  | 5 => branch s .e 42
  | 6 => ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8 - 1)).setRip (s.rip + 4)
  | 7 => ShellSize.X86_64.multiplied s .r11 s.regs.r8 184 7
  | 8 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.rdx s.flags)).setReg .q .r11 (s.regs.r11 + s.regs.rdx)).setRip (s.rip + 3)
  | 9 => cmp s .d (s.mem.readSize .d (s.regs.r11 + 4)) 2 5
  | 10 => branch s .ne (-27)
  | 11 => load s .rax (s.regs.r11 + 152) 7
  | 12 => cmp s .q s.regs.rax s.regs.r10 3
  | 13 => branch s .a (-39)
  | 14 => (s.setReg .q .r10 s.regs.rax).setRip (s.rip+3)
  | 15 => (s.setReg .q .r9 (s.regs.r8 + 1)).setRip (s.rip+4)
  | 16 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + delta)
  | 17 => store s s.regs.rcx s.regs.r9 3
  | 18 => cmp s .q s.regs.r9 0 4
  | 19 => branch s .e 27
  | 20 => ((s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9 - 1)).setRip (s.rip + 4)
  | 21 => ShellSize.X86_64.multiplied s .rax s.regs.r9 184 7
  | 22 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rax s.flags)).setReg .q .rdx (s.regs.rdx + s.regs.rax)).setRip (s.rip + 3)
  | 23 => ShellSize.X86_64.multiplied s .r9 s.regs.r9 (s.mem.readSize .q s.regs.rdi) 4
  | 24 => (s.setReg .q .rsi (s.regs.rsi + s.regs.r9 * 8)).setRip (s.rip+4)
  | 25 => callEffect s
  | 26 => zero s .rax 2
  | 27 => ((s.setFlags (Flags.add .q p 8 s.flags)).setReg .q .rsp (p + 8)).setRip (s.rip + 4)
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

abbrev effect := effectWith back

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, cmp, load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have instr : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.mov .d (.reg .r9) (.imm 0), 6⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.jcc .e 42, 2⟩ := rfl
  rw [instr]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.imulr .q .r11 (.reg .r8) (some 184), 7⟩ := rfl
  rw [instr]
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]
  rfl

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.bin .add .q (.reg .r11) (.reg .rdx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.bin .cmp .d (.mem {base := some .r11, disp := 4}) (.imm 2), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.jcc .ne (-27), 2⟩ := rfl
  rw [instr]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 152}), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.jcc .a (-39), 2⟩ := rfl
  rw [instr]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have instr : instructions[15]! = ⟨.lea .q .r9 {base := some .r8, disp := 1}, 4⟩ := rfl
  rw [instr]
  solveStep running

private theorem jump16 (s : Cpu) (delta : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel delta), 2⟩ s = effectWith delta 16 s :=
  ShellAddress.X86_64.jump s delta 2 running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = effect 16 s := by
  have op : instructions[16]! = ⟨.jmp (.rel back), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump16 s back running)

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have instr : instructions[17]! = ⟨.mov .q (.mem {base := some .rcx}) (.reg .r9), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.jcc .e 27, 2⟩ := rfl
  rw [instr]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  have instr : instructions[21]! = ⟨.imulr .q .rax (.reg .r9) (some 184), 7⟩ := rfl
  rw [instr]
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]
  rfl

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  have instr : instructions[22]! = ⟨.bin .add .q (.reg .rdx) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  have instr : instructions[23]! = ⟨.imulr .q .r9 (.mem {base := some .rdi}) none, 4⟩ := rfl
  rw [instr]
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, effect, effectWith, ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied]

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  have instr : instructions[24]! = ⟨.lea .q .rsi {base := some .rsi, index := some .r9, scale := .s8}, 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + callDelta)) = true) :
    X86.step instructions[25]! s = effect 25 s := by
  have instr : instructions[25]! = ⟨.call (.rel callDelta), 5⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  have instr : instructions[26]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.zero_reg32 s .rax 2 running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  have instr : instructions[27]! = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[28]! s = effect 28 s := by
  have instr : instructions[28]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect (i : Fin 29) (s : Cpu) (running : s.ms = none)
    (callable : i.val = 25 → canonical (s.rip + 5 + callDelta) = true)
    (returning : i.val = 28 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect25 s running (by rw [← BitVec.add_assoc]; exact callable rfl)
  · exact instructionEffect26 s running
  · exact instructionEffect27 s running
  · exact instructionEffect28 s running (returning rfl)

end Libp2p.PeerEvict.X86_64
