import Proofs.VarintPutX86_64
import Models.OnStreamCloseX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.OnStreamClose.X86_64
open X86
open Libp2p.Slot (high32 low32)


def load (s : Cpu) (target : GPR) (address : Val) (len : Nat) : Cpu :=
  (s.setReg .q target (s.mem.readSize .q address)).setRip (s.rip + BitVec.ofNat 64 len)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def advanced (s : Cpu) (width : Nat) : Cpu := s.setRip (s.rip + BitVec.ofNat 64 width)

def shiftRight32 (s : Cpu) (r : GPR) : Cpu :=
  let a := s.regs.get r
  let z := high32 a
  let (cf, s₁) := s.undefBit
  let (of, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  advanced ((s₃.setFlags (Flags.shiftFlags .shr .q a z 32 cf of af s.flags)).setReg .q r z) 4


def stepEffect (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => load s .r8 (s.regs.rsi+16) 4
  | 1 => (s.setReg .d .r9 (Value.trunc .d s.regs.r8)).setRip (s.rip + 3)
  | 2 => cmp s .q s.regs.r9 (s.mem.readSize .q (s.regs.rdi+1320)) 7
  | 3 => branch s .ae 64
  | 4 => ShellSize.X86_64.multiplied s .r9 s.regs.r9 368 7
  | 5 =>
    let right := s.mem.readSize .q (s.regs.rdi+1312)
    ((s.setFlags (Flags.add .q s.regs.r9 right s.flags)).setReg .q .r9 (s.regs.r9 + right)).setRip (s.rip + 7)
  | 6 => load s .r10 (s.regs.rdi + s.regs.r9) 4
  | 7 => shiftRight32 s .r8
  | 8 => cmp s .d (Value.trunc .d s.regs.r10) (Value.trunc .d s.regs.r8) 3
  | 9 => branch s .ne 37
  | 10 => shiftRight32 s .r10
  | 11 => branch s .e 31
  | 12 => cmp s .q (s.mem.readSize .q (s.regs.rdi + s.regs.r9 + 32)) 3 6
  | 13 => branch s .ne 23
  | 14 => load s .rcx (s.regs.rdi + s.regs.r9 + 24) 5
  | 15 => (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rcx &&& 128#64) s.undefBit.1 s.flags)).setRip (s.rip + 7)
  | 16 => branch s .e 9
  | 17 =>
    let v := s.regs.rcx ||| 8#64
    ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rcx v).setRip (s.rip + 4)
  | 18 => ({s with mem := s.mem.writeSize .q (s.regs.rdi + s.regs.r9 + 24) s.regs.rcx} : Cpu).setRip (s.rip + 5)
  | 19 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2800
set_option maxHeartbeats 600000

private theorem shift_step (s : Cpu) (r : GPR) (running : s.ms = none) :
    step ⟨.shift .shr .q (.reg r) (.imm8 32), 4⟩ s = shiftRight32 s r := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Flags.shiftCount, shiftRight32, high32, advanced]

set_option linter.unusedSimpArgs false in
private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  have op : instructions[0]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := 1320}), 7⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.jcc .ae 64, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.imulr .q .r9 (.reg .r9) (some 368), 7⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]
  rfl

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 1312}), 7⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .r9}), 4⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.shift .shr .q (.reg .r8) (.imm8 32), 4⟩ := rfl
  rw [op]
  exact shift_step s .r8 running

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.bin .cmp .d (.reg .r10) (.reg .r8), 3⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.jcc .ne 37, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.shift .shr .q (.reg .r10) (.imm8 32), 4⟩ := rfl
  rw [op]
  exact shift_step s .r10 running

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.jcc .e 31, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.bin .cmp .q (.mem {base := some .rdi, index := some .r9, disp := 32}) (.imm 3), 6⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.jcc .ne 23, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, index := some .r9, disp := 24}), 5⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.bin .test .q (.reg .rcx) (.imm 128), 7⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.jcc .e 9, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.bin .or .q (.reg .rcx) (.imm 8), 4⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.mov .q (.mem {base := some .rdi, index := some .r9, disp := 24}) (.reg .rcx), 5⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte,stepEffect]

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  exact ShellSize.X86_64.zero_reg32 s .rax 2 running

private theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = stepEffect s 20 := by
  have op : instructions[20]! = ⟨.ret, 1⟩ := rfl
  rw [op]
  change _ =
    if canonical (s.mem.readSize .q s.regs.rsp)
    then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")
  by_cases target : canonical (s.mem.readSize .q s.regs.rsp) = true
  · rw [if_pos target]
    exact ShellSize.X86_64.return_step s running target
  · simp only [step, Cpu.stopped, running, Op.lockIllegal, Op.anyLocked, Op.lockable,
      Bool.false_or, Bool.or_false, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Cpu.readMem, Regs.get, target, Option.isSome_none, if_false]



theorem instruction_effect (i : Fin 21) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site0 s running
  · exact site1 s running
  · exact site2 s running
  · exact site3 s running
  · exact site4 s running
  · exact site5 s running
  · exact site6 s running
  · exact site7 s running
  · exact site8 s running
  · exact site9 s running
  · exact site10 s running
  · exact site11 s running
  · exact site12 s running
  · exact site13 s running
  · exact site14 s running
  · exact site15 s running
  · exact site16 s running
  · exact site17 s running
  · exact site18 s running
  · exact site19 s running
  · exact site20 s running

end Libp2p.OnStreamClose.X86_64
