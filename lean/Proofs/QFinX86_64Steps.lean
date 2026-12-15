import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.QFinX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.QFin.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def shiftLeft (s : Cpu) : Cpu :=
  let a := s.regs.r10
  let z := a <<< (32 : Nat)
  let (cf, s₁) := s.undefBit
  let (of, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  ((s₃.setFlags (Flags.shiftFlags .shl .q a z 32 cf of af s.flags)).setReg .q .r10 z).setRip (s.rip+4)

def combine (s : Cpu) (r : GPR) (x : Val) : Cpu :=
  let v := x ||| s.regs.rcx
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q r v).setRip (s.rip + 3)

def plus (s : Cpu) (r : GPR) (x y : Val) : Cpu :=
  ((s.setFlags (Flags.add .q x y s.flags)).setReg .q r (x+y)).setRip (s.rip+3)

def effect (i : Fin 23) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .rdx (s.regs.rdx+16) 4
  | 1 => (s.setReg .d .rcx (Value.trunc .d s.regs.rdx)).setRip (s.rip + 2)
  | 2 => load s .r9 (s.regs.rdi+1320) 7
  | 3 | 8 => cmp s .q s.regs.rcx s.regs.r9 3
  | 4 => branch s .ae 53
  | 5 => load s .rax (s.regs.rdi+1488) 7
  | 6 => plus s .rax s.regs.rax s.regs.rdi
  | 7 => (s.setReg .d .rcx (s.mem.readSize .d (s.regs.rax+s.regs.rcx*4))).setRip (s.rip+3)
  | 9 => branch s .ae 35
  | 10 => ShellSize.X86_64.multiplied s .r8 s.regs.rcx 368 7
  | 11 =>
    let right := s.mem.readSize .q (s.regs.rdi+1312)
    ((s.setFlags (Flags.add .q s.regs.r8 right s.flags)).setReg .q .r8 (s.regs.r8 + right)).setRip (s.rip + 7)
  | 12 => plus s .rdi s.regs.rdi s.regs.r8
  | 13 => load s .r10 s.regs.rdi 3
  | 14 => (s.setReg .q .rax s.regs.r10).setRip (s.rip+3)
  | 15 => OnStreamClose.X86_64.shiftRight32 s .rax
  | 16 => branch s .e 6
  | 17 => cmp s .q s.regs.rdx (s.mem.readSize .q (s.regs.rdi+16)) 4
  | 18 => branch s .e 3
  | 19 => zero s .rax 2
  | 20 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | 21 => shiftLeft s
  | _ => combine s .r10 s.regs.r10

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, combine, plus, zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .d (.reg .rcx) (.reg .rdx), 2⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1320}), 7⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.jcc .ae 53, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1488}), 7⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .d (.reg .rcx) (.mem {base := some .rax, index := some .rcx, scale := .s4}), 3⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.jcc .ae 35, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.imulr .q .r8 (.reg .rcx) (some 368), 7⟩ s = _
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]; rfl

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := 1312}), 7⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rdi}), 3⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.shiftCount, shiftLeft, OnStreamClose.X86_64.shiftRight32, OnStreamClose.X86_64.advanced, Slot.high32, effect]

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.jcc .e 6, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.jcc .e 3, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[20]! s = effect 20 s := by
  have instr : instructions[20]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.shift .shl .q (.reg .r10) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.shiftCount, shiftLeft, OnStreamClose.X86_64.shiftRight32, OnStreamClose.X86_64.advanced, Slot.high32, effect]

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .or .q (.reg .r10) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect (i : Fin 23) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 20 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect20 s running (returning (by decide))
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running

end Libp2p.QFin.X86_64
