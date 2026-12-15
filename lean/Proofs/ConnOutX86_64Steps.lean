import Proofs.VarintPutX86_64
import Models.ConnOutX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ConnOut.X86_64
open X86
set_option linter.unusedSimpArgs false

def msDelta : Val := -1672
def noiseDelta : Val := -15371

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def back : Val := -20

def effectWith (delta : Val) (i : Fin 26) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 168 s.flags)).setReg .q .rsp (p - 168)).setRip (s.rip + 7)
  | 1 => store s p s.regs.rdi 4
  | 2 => (s.setReg .q .rdi s.regs.rdx).setRip (s.rip+3)
  | 3 => (s.setReg .q .rdx (p+16)).setRip (s.rip+5)
  | 4 => callEffect msDelta s
  | 5 => load s .rdi p 4
  | 6 => (s.setReg .q .rsi (p+16)).setRip (s.rip+5)
  | 7 => (s.setReg .q .rdx (p+8)).setRip (s.rip+5)
  | 8 => callEffect noiseDelta s
  | 9 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 10 => branch s .ne 54
  | 11 => load s .r9 p 4
  | 12 => load s .r8 (p+8) 5
  | 13 => ((s.setFlags (Flags.add .q s.regs.r9 160 s.flags)).setReg .q .r9 (s.regs.r9+160)).setRip (s.rip+7)
  | 14 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.r8 s.flags)).setReg .q .r9 (s.regs.r9+s.regs.r8)).setRip (s.rip+3)
  | 15 => (s.setReg .q .rsi (p+24)).setRip (s.rip+5)
  | 16 => load s .rcx (p+16) 5
  | 17 => (s.setReg .d .rdx 0).setRip (s.rip + 5)
  | 18 => cmp s .q s.regs.rdx s.regs.rcx 3
  | 19 => branch s .e 15
  | 20 => (s.setReg .q .r8 ((s.mem.read (s.regs.rsi + s.regs.rdx)).setWidth 64)).setRip (s.rip + 5)
  | 21 => ({s with mem := s.mem.write (s.regs.r9 + s.regs.rdx) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  | 22 => ((s.setFlags (Flags.add .q s.regs.rdx 1 s.flags)).setReg .q .rdx (s.regs.rdx + 1)).setRip (s.rip + 4)
  | 23 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + delta)
  | 24 => ((s.setFlags (Flags.add .q p 168 s.flags)).setReg .q .rsp (p + 168)).setRip (s.rip + 7)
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
  have instr : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 168), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + msDelta)) = true) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.call (.rel msDelta), 5⟩ := rfl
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

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + noiseDelta)) = true) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.call (.rel noiseDelta), 5⟩ := rfl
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

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.jcc .ne 54, 2⟩ := rfl
  rw [instr, ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsp}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.bin .add .q (.reg .r9) (.imm 160), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.bin .add .q (.reg .r9) (.reg .r8), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have instr : instructions[15]! = ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have instr : instructions[16]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have instr : instructions[17]! = ⟨.mov .d (.reg .rdx) (.imm 0), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.jcc .e 15, 2⟩ := rfl
  rw [instr, ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rdx}), 5⟩ := rfl
  rw [instr]
  have trunc : ∀ x : BitVec 8, Value.trunc .b (x.setWidth 64) = x.setWidth 64 := by decide +kernel
  change _ = (s.setReg .q .r8 ((s.mem.read (s.regs.rsi + s.regs.rdx)).setWidth 64)).setRip (s.rip + 5)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte, Mem.readSize, Mem.readN, Size.bytes, trunc]

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  have instr : instructions[21]! = ⟨.mov .b (.mem {base := some .r9, index := some .rdx}) (.reg .r8), 4⟩ := rfl
  rw [instr]
  change _ = ({s with mem := s.mem.write (s.regs.r9 + s.regs.rdx) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  have instr : instructions[22]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
  rw [instr]
  solveStep running

private theorem jump23 (s : Cpu) (delta : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel delta), 2⟩ s = effectWith delta 23 s :=
  ShellAddress.X86_64.jump s delta 2 running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  have instr : instructions[23]! = ⟨.jmp (.rel back), 2⟩ := rfl
  exact (congrArg (fun op => step op s) instr).trans (jump23 s back running)

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  have instr : instructions[24]! = ⟨.bin .add .q (.reg .rsp) (.imm 168), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[25]! s = effect 25 s := by
  have instr : instructions[25]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 26) (s : Cpu) (running : s.ms = none)
    (ms : i.val = 4 → canonical (s.rip + 5 + msDelta) = true)
    (noise : i.val = 8 → canonical (s.rip + 5 + noiseDelta) = true)
    (returning : i.val = 25 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running (by rw [← BitVec.add_assoc]; exact ms rfl)
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running (by rw [← BitVec.add_assoc]; exact noise rfl)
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
  · exact instructionEffect25 s running (returning rfl)

end Libp2p.ConnOut.X86_64
