import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.ScoreInvalidX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ScoreInvalid.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def test (s : Cpu) (x : Val) (n : Val) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q x s.undefBit.1 s.flags)).setRip (s.rip+n)

def plus (s : Cpu) (r : GPR) (x y n : Val) : Cpu :=
  ((s.setFlags (Flags.add .q x y s.flags)).setReg .q r (x+y)).setRip (s.rip+n)

def effect (i : Fin 23) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .rdx (s.regs.rsi+8) 4
  | 1 => load s .rax (s.regs.rdi+920) 7
  | 2 | 8 => test s s.regs.rax 3
  | 3 => branch s .e 37
  | 4 => ShellSize.X86_64.multiplied s .rcx s.regs.rdx 456 7
  | 5 => plus s .rcx s.regs.rcx (s.mem.readSize .q (s.regs.rdi+1344)) 7
  | 6 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 7 => load s .rax s.regs.rcx 3
  | 9 => branch s .e 12
  | 10 => load s .rax (s.regs.rcx+8) 4
  | 11 => test s (s.regs.rax &&& 2) 6
  | 12 => branch s .ne 3
  | 13 => zero s .rax 2
  | 14 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | 15 => load s .rax (s.regs.rdi+1352) 7
  | 16 => ShellSize.X86_64.multiplied s .rax s.regs.rax (s.mem.readSize .q s.regs.rsi) 4
  | 17 => plus s .rax s.regs.rax s.regs.rdx 3
  | 18 => ShellSize.X86_64.multiplied s .rax s.regs.rax 64 4
  | 19 => plus s .rax s.regs.rax (s.mem.readSize .q (s.regs.rdi+1360)) 7
  | 20 => plus s .rdi s.regs.rdi s.regs.rax 3
  | 21 => plus s .rdi s.regs.rdi 48 4
  | _ => plus s .rsi s.regs.rsi 16 4

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, test, plus, zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 920}), 7⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.jcc .e 37, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.imulr .q .rcx (.reg .rdx) (some 456), 7⟩ s = _
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]; rfl

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, disp := 1344}), 7⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.jcc .e 12, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.jcc .ne 3, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[14]! s = effect 14 s := by
  have instr : instructions[14]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1352}), 7⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.imulr .q .rax (.mem {base := some .rsi}) none, 4⟩ s = _
  simp [step,effect,ShellSize.X86_64.multiplied,Cpu.stopped,Op.lockIllegal,running,show imulrEncodable .q = true by decide,Cpu.readOperand,Cpu.getReg,Cpu.readMem,Ea.addr,Ea.offset,Regs.get,ShellSize.X86_64.imul_low]

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.imulr .q .rax (.reg .rax) (some 64), 4⟩ s = _
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]; rfl

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 1360}), 7⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.imm 48), 4⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .add .q (.reg .rsi) (.imm 16), 4⟩ s = _
  solveStep running

theorem instructionEffect (i : Fin 23) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 14 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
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
  · exact instructionEffect14 s running (returning (by decide))
  · exact instructionEffect15 s running
  · exact instructionEffect16 s running
  · exact instructionEffect17 s running
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running

end Libp2p.ScoreInvalid.X86_64
