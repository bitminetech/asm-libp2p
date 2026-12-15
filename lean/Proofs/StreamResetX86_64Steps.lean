import Proofs.VarintPutX86_64
import Models.StreamResetX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.StreamReset.X86_64
open X86
set_option linter.unusedSimpArgs false

def heapDelta : Val := -36450

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def effectWith (back : Val) (i : Fin 25) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 24 s.flags)).setReg .q .rsp (p - 24)).setRip (s.rip + 4)
  | 1 => store s (p+8) s.regs.rdi 5
  | 2 => load s .rcx s.regs.rsi 3
  | 3 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx
      (s.regs.rcx+s.regs.rdi)).setRip (s.rip+3)
  | 4 => store s (p+16) s.regs.rcx 5
  | 5 => load s .rdx (s.regs.rcx+88) 4
  | 6 => (s.setFlags (Flags.sub .q s.regs.rdx (-1) s.flags)).setRip (s.rip+4)
  | 7 => if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+32) else s.setRip (s.rip+2)
  | 8 => load s .rax (s.regs.rdi+s.regs.rdx) 4
  | 9 => store s (s.regs.rcx+88) s.regs.rax 4
  | 10 => store s p s.regs.rdx 4
  | 11 => (s.setReg .q .rsi p).setRip (s.rip+3)
  | 12 => callEffect heapDelta s
  | 13 => load s .rdi (p+8) 5
  | 14 => load s .rcx (p+16) 5
  | 15 => s.setRipChecked (s.rip+2+back)
  | 16 => store s (s.regs.rcx+96) s.regs.rdx 4
  | 17 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip+2)
  | 18 => store s (s.regs.rcx+104) s.regs.rax 4
  | 19 => load s .rdx (s.regs.rcx+24) 4
  | 20 =>
    let v := s.regs.rdx ||| 32
    ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rdx v).setRip (s.rip+4)
  | 21 =>
    let v := s.regs.rdx &&& (-129)
    ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rdx v).setRip (s.rip+7)
  | 22 => store s (s.regs.rcx+24) s.regs.rdx 4
  | 23 => ((s.setFlags (Flags.add .q p 24 s.flags)).setReg .q .rsp (p + 24)).setRip (s.rip + 4)
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

def back : Val := -42
def effect := effectWith back

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store, callEffect, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have instr : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have instr : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdi), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have instr : instructions[2]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have instr : instructions[3]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have instr : instructions[4]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have instr : instructions[5]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 88}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have instr : instructions[6]! = ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have instr : instructions[7]! = ⟨.jcc .e 32, 2⟩ := rfl
  rw [instr]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have instr : instructions[8]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have instr : instructions[9]! = ⟨.mov .q (.mem {base := some .rcx, disp := 88}) (.reg .rax), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have instr : instructions[10]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have instr : instructions[11]! = ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) (passed : canonical (s.rip + (5#64 + heapDelta)) = true) :
    X86.step instructions[12]! s = effect 12 s := by
  have instr : instructions[12]! = ⟨.call (.rel heapDelta), 5⟩ := rfl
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

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have instr : instructions[13]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
  rw [instr]
  solveStep running

private theorem jump15 (s : Cpu) (delta : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel delta), 2⟩ s = effectWith delta 15 s :=
  ShellAddress.X86_64.jump s delta 2 running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have instr : instructions[15]! = ⟨.jmp (.rel back), 2⟩ := rfl
  exact (congrArg (fun op => step op s) instr).trans (jump15 s back running)

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have instr : instructions[16]! = ⟨.mov .q (.mem {base := some .rcx, disp := 96}) (.reg .rdx), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have instr : instructions[17]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have instr : instructions[18]! = ⟨.mov .q (.mem {base := some .rcx, disp := 104}) (.reg .rax), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have instr : instructions[19]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 24}), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.bin .or .q (.reg .rdx) (.imm 32), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  have instr : instructions[21]! = ⟨.bin .and .q (.reg .rdx) (.imm (-129)), 7⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  have instr : instructions[22]! = ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.reg .rdx), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  have instr : instructions[23]! = ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ := rfl
  rw [instr]
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[24]! s = effect 24 s := by
  have instr : instructions[24]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 25) (s : Cpu) (running : s.ms = none)
    (call : i.val = 12 → canonical (s.rip + 5 + heapDelta) = true)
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
  · exact instructionEffect12 s running (by rw [← BitVec.add_assoc]; exact call rfl)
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
  · exact instructionEffect24 s running (returning rfl)

end Libp2p.StreamReset.X86_64
