import Proofs.BehaviourPenaltyX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.ScoreMeshLeaveX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ScoreMeshLeave.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def test (s : Cpu) (x : Val) (n : Val) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q x s.undefBit.1 s.flags)).setRip (s.rip+n)

def plus (s : Cpu) (r : GPR) (x y n : Val) : Cpu :=
  ((s.setFlags (Flags.add .q x y s.flags)).setReg .q r (x+y)).setRip (s.rip+n)

open BehaviourPenalty.X86_64 (Masked masked_simd)

def compareLow (s : Cpu) :=
  let a := (s.getXmm .x1).setWidth 64
  let b := (s.getXmm .x0).setWidth 64
  let f := SoftFloat.preFlags SoftFloat.binary64 false a b
  (({s with mxcsr := s.mxcsr ||| f} : Cpu).setFlags
    (Flags.fcmpFlags (SoftFloat.fcmp SoftFloat.binary64 a b) s.flags)).setRip (s.rip+4)

def arith (s : Cpu) (op : VArithOp) (b : BitVec 128) :=
  let v := varithLow op .q (mxcsrRC s.mxcsr) (s.getXmm .x1) (b.setWidth 64)
  (({s with mxcsr := s.mxcsr ||| v.2} : Cpu).setXmm .x1 v.1).setRip (s.rip+4)

def effect (i : Fin 27) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .rax s.regs.rcx 3
  | 1 | 4 => test s s.regs.rax 3
  | 2 => branch s .e 88
  | 3 => load s .rax s.regs.rsi 3
  | 5 => branch s .e 80
  | 6 => load s .rax (s.regs.rsi+8) 4
  | 7 | 10 => test s (s.regs.rax &&& 2) 6
  | 8 => branch s .e 68
  | 9 => load s .rax s.regs.rdi 3
  | 11 => branch s .e 57
  | 12 => load s .rax s.regs.rdx 3
  | 13 =>
    let a := s.regs.rax
    let b := s.mem.readSize .q (s.regs.rdi+8)
    ((s.setFlags (Flags.sub .q a b s.flags)).setReg .q .rax (a-b)).setRip (s.rip+4)
  | 14 => cmp s .q s.regs.rax (s.mem.readSize .q (s.regs.rsi+408)) 7
  | 15 => branch s .be 41
  | 16 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.rdi+32)).setWidth 128)).setRip (s.rip+5)
  | 17 => (s.setXmm .x1 ((s.mem.readSize .q (s.regs.rsi+392)).setWidth 128)).setRip (s.rip+8)
  | 18 => compareLow s
  | 19 => branch s .be 22
  | 20 => arith s .sub (s.getXmm .x0)
  | 21 => arith s .mul (s.getXmm .x1)
  | 22 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.rdi+40)).setWidth 128)).setRip (s.rip+5)
  | 23 => arith s .add (s.getXmm .x0)
  | 24 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+40) ((s.getXmm .x1).setWidth 64)} : Cpu).setRip (s.rip+5)
  | 25 => OnStreamClose.X86_64.zero s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, test, plus, OnStreamClose.X86_64.zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.jcc .e 88, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.jcc .e 80, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.jcc .e 68, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.jcc .e 57, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 408}), 7⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.jcc .be 41, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.vmovsld .q .x0 {base := some .rdi, disp := 32}, 5⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.vmovsld .q .x1 {base := some .rsi, disp := 392}, 8⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.vcomis false .q .x1 .x0, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,arith,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide]

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.jcc .be 22, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.varith .sub .q .x1 .x0, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,arith,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide]

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.varith .mul .q .x1 .x1, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,arith,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide]

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.vmovsld .q .x0 {base := some .rdi, disp := 40}, 5⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.varith .add .q .x1 .x0, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,arith,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide]

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.vmovsst .q {base := some .rdi, disp := 40} .x1, 5⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[26]! s = effect 26 s := by
  have instr : instructions[26]! = ⟨.ret, 1⟩ := rfl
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


theorem instructionEffect (i : Fin 27) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 26 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (mask : 18 ≤ i.val → Masked s) :
    X86.step instructions[i.val]! s = effect i s := by
  have hi := i.isLt
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect18 s running (mask (by decide))
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running (mask (by decide))
  · exact instructionEffect21 s running (mask (by decide))
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running (mask (by decide))
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running (returning (by decide))

end Libp2p.ScoreMeshLeave.X86_64
