import Proofs.BehaviourPenaltyX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.ScoreDeliveryX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ScoreDelivery.X86_64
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
  let a := (s.getXmm .x0).setWidth 64
  let b := (s.getXmm .x3).setWidth 64
  let f := SoftFloat.preFlags SoftFloat.binary64 false a b
  (({s with mxcsr := s.mxcsr ||| f} : Cpu).setFlags
    (Flags.fcmpFlags (SoftFloat.fcmp SoftFloat.binary64 a b) s.flags)).setRip (s.rip+4)

def takeMin (s : Cpu) :=
  let b := (s.getXmm .x3).setWidth 64
  let f := vminmaxFlags .q (s.getXmm .x0) b
  (({s with mxcsr := s.mxcsr ||| f} : Cpu).setXmm .x0
    (vminmaxLow false .q (s.getXmm .x0) b)).setRip (s.rip+4)

def effect (i : Fin 55) (s : Cpu) : Cpu :=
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
  | 13 => OnStreamClose.X86_64.zero s .rax 2
  | 14 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | 15 => load s .rax (s.regs.rdi+1352) 7
  | 16 => ShellSize.X86_64.multiplied s .rax s.regs.rax (s.mem.readSize .q s.regs.rsi) 4
  | 17 => plus s .rax s.regs.rax s.regs.rdx 3
  | 18 => ShellSize.X86_64.multiplied s .rax s.regs.rax 64 4
  | 19 => plus s .rax s.regs.rax (s.mem.readSize .q (s.regs.rdi+1360)) 7
  | 20 => plus s .rdi s.regs.rdi s.regs.rax 3
  | 21 => (s.setReg .q .rax 0x3ff0000000000000).setRip (s.rip+10)
  | 22 => (s.setXmm .x2 (s.regs.rax.setWidth 128)).setRip (s.rip+5)
  | 23 => load s .rax (s.regs.rsi+16) 4
  | 24 => test s s.regs.rax 3
  | 25 => branch s .e 46
  | 26 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.rdi+24)).setWidth 128)).setRip (s.rip+5)
  | 27 => BehaviourPenalty.X86_64.add s .x0 .x2
  | 28 => (s.setXmm .x3 ((s.mem.readSize .q (s.regs.rcx+368)).setWidth 128)).setRip (s.rip+8)
  | 29 => compareLow s
  | 30 => branch s .p 8
  | 31 => branch s .ne 12
  | 32 => (s.setXmm .x0 (s.getXmm .x0 ||| s.getXmm .x3)).setRip (s.rip+4)
  | 33 => s.setRipChecked (s.rip+2+10)
  | 34 => BehaviourPenalty.X86_64.add s .x0 .x3
  | 35 => s.setRipChecked (s.rip+2+4)
  | 36 => takeMin s
  | 37 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+24) ((s.getXmm .x0).setWidth 64)} : Cpu).setRip (s.rip+5)
  | 38 => load s .rax s.regs.rdi 3
  | 39 => test s (s.regs.rax &&& 2) 6
  | 40 => branch s .e 46
  | 41 => (s.setXmm .x0 ((s.mem.readSize .q (s.regs.rdi+32)).setWidth 128)).setRip (s.rip+5)
  | 42 => BehaviourPenalty.X86_64.add s .x0 .x2
  | 43 => (s.setXmm .x3 ((s.mem.readSize .q (s.regs.rcx+400)).setWidth 128)).setRip (s.rip+8)
  | 44 => compareLow s
  | 45 => branch s .p 8
  | 46 => branch s .ne 12
  | 47 => (s.setXmm .x0 (s.getXmm .x0 ||| s.getXmm .x3)).setRip (s.rip+4)
  | 48 => s.setRipChecked (s.rip+2+10)
  | 49 => BehaviourPenalty.X86_64.add s .x0 .x3
  | 50 => s.setRipChecked (s.rip+2+4)
  | 51 => takeMin s
  | 52 => ({s with mem := s.mem.writeSize .q (s.regs.rdi+32) ((s.getXmm .x0).setWidth 64)} : Cpu).setRip (s.rip+5)
  | 53 => OnStreamClose.X86_64.zero s .rax 2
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
  change step ⟨.mov .q (.reg .rax) (.imm 0x3ff0000000000000), 10⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.vmovg true .q .x2 .rax, 5⟩ s = _
  simp only [step,Cpu.stopped,running,Op.lockIllegal,Op.anyLocked, Bool.false_and, Option.isSome_none,Bool.false_eq_true,if_false,Cpu.getReg,Regs.get,ShellSize.X86_64.trunc_quad]
  rfl

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.jcc .e 46, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.vmovsld .q .x0 {base := some .rdi, disp := 24}, 5⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.varith .add .q .x0 .x2, 4⟩ s = _
  exact BehaviourPenalty.X86_64.add_step _ _ _ running mask

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.vmovsld .q .x3 {base := some .rcx, disp := 368}, 8⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.vcomis false .q .x0 .x3, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide] <;> rfl

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.jcc .p 8, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.jcc .ne 12, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.vbin .orpd .x0 .x3, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide] <;> rfl

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.jmp (.rel 10), 2⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.varith .add .q .x0 .x3, 4⟩ s = _
  exact BehaviourPenalty.X86_64.add_step _ _ _ running mask

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.jmp (.rel 4), 2⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.vminmax false .q .x0 .x3, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide] <;> rfl

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.vmovsst .q {base := some .rdi, disp := 24} .x0, 5⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.jcc .e 46, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.vmovsld .q .x0 {base := some .rdi, disp := 32}, 5⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.varith .add .q .x0 .x2, 4⟩ s = _
  exact BehaviourPenalty.X86_64.add_step _ _ _ running mask

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.vmovsld .q .x3 {base := some .rcx, disp := 400}, 8⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.vcomis false .q .x0 .x3, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide] <;> rfl

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.jcc .p 8, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.jcc .ne 12, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.vbin .orpd .x0 .x3, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide] <;> rfl

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.jmp (.rel 10), 2⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.varith .add .q .x0 .x3, 4⟩ s = _
  exact BehaviourPenalty.X86_64.add_step _ _ _ running mask

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.jmp (.rel 4), 2⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) (mask : Masked s) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.vminmax false .q .x0 .x3, 4⟩ s = _
  simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal,Op.anyLocked,Bool.false_and,masked_simd _ mask]
  simp [effect,compareLow,takeMin,vbinApply,vbinFlags,Cpu.getXmm,Cpu.setXmm,running,show (Size.q == Size.q) = true by decide,show VBinKind.orpd.isMinMax = false by decide] <;> rfl

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.vmovsst .q {base := some .rdi, disp := 32} .x0, 5⟩ s = _
  simp [step,Cpu.stopped,running,Op.lockIllegal,Ea.addr,Ea.offset,Regs.get,Cpu.readMem,Cpu.writeMem,Cpu.getReg,effect,Value.trunc,Size.mask,widthMask]

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[54]! s = effect 54 s := by
  have instr : instructions[54]! = ⟨.ret, 1⟩ := rfl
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

theorem instructionEffect (i : Fin 55) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 14 ∨ i.val = 54 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (mask : 27 ≤ i.val → Masked s) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect23 s running
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running
  · exact instructionEffect27 s running (mask (by decide))
  · exact instructionEffect28 s running
  · exact instructionEffect29 s running (mask (by decide))
  · exact instructionEffect30 s running
  · exact instructionEffect31 s running
  · exact instructionEffect32 s running (mask (by decide))
  · exact instructionEffect33 s running
  · exact instructionEffect34 s running (mask (by decide))
  · exact instructionEffect35 s running
  · exact instructionEffect36 s running (mask (by decide))
  · exact instructionEffect37 s running
  · exact instructionEffect38 s running
  · exact instructionEffect39 s running
  · exact instructionEffect40 s running
  · exact instructionEffect41 s running
  · exact instructionEffect42 s running (mask (by decide))
  · exact instructionEffect43 s running
  · exact instructionEffect44 s running (mask (by decide))
  · exact instructionEffect45 s running
  · exact instructionEffect46 s running
  · exact instructionEffect47 s running (mask (by decide))
  · exact instructionEffect48 s running
  · exact instructionEffect49 s running (mask (by decide))
  · exact instructionEffect50 s running
  · exact instructionEffect51 s running (mask (by decide))
  · exact instructionEffect52 s running
  · exact instructionEffect53 s running
  · exact instructionEffect54 s running (returning (by decide))

end Libp2p.ScoreDelivery.X86_64
