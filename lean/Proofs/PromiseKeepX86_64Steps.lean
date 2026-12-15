import Proofs.VarintPutX86_64
import Models.PromiseKeepX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.PromiseKeep.X86_64
open X86

def load (s : Cpu) (target : GPR) (address : Val) (len : Nat) : Cpu :=
  (s.setReg .q target (s.mem.readSize .q address)).setRip (s.rip + BitVec.ofNat 64 len)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def logic (s : Cpu) (reg : GPR) (v : Val) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q reg v).setRip (s.rip + 3)

def stepEffectWith (back inner : Val) (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => (s.setReg .d .rcx 1024).setRip (s.rip + 5)
  | 1 => (s.setReg .q .r8 (-1)).setRip (s.rip + 7)
  | 2 => load s .rdx s.regs.rdi 3
  | 3 => cmp s .q s.regs.rcx 0 4
  | 4 => branch s .e 77
  | 5 => load s .rax s.regs.rsi 3
  | 6 => cmp s .q s.regs.rax s.regs.r8 3
  | 7 => branch s .e 59
  | 8 => load s .rax (s.regs.rsi + 16) 4
  | 9 => cmp s .q s.regs.rax s.regs.rdx 3
  | 10 => branch s .ne 50
  | 11 => (s.setReg .d .r9 0).setRip (s.rip + 6)
  | 12 => (s.setReg .d .r10 0).setRip (s.rip + 6)
  | 13 => cmp s .q s.regs.r9 s.regs.rdx 3
  | 14 => branch s .e 24
  | 15 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rdi + s.regs.r9 + 8)))).setRip (s.rip + 6)
  | 16 => (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.rsi + s.regs.r9 + 24)))).setRip (s.rip + 6)
  | 17 => logic s .rax (s.regs.rax ^^^ s.regs.r11)
  | 18 => logic s .r10 (s.regs.r10 ||| s.regs.rax)
  | 19 => ((s.setFlags (Flags.add .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9 + 1)).setRip (s.rip + 4)
  | 20 => s.setRipChecked (s.rip + 2#64 + inner)
  | 21 => cmp s .q s.regs.r10 0 4
  | 22 => branch s .ne 3
  | 23 => ({s with mem := s.mem.writeSize .q s.regs.rsi s.regs.r8} : Cpu).setRip (s.rip + 3)
  | 24 => ((s.setFlags (Flags.add .q s.regs.rsi 56 s.flags)).setReg .q .rsi (s.regs.rsi + 56)).setRip (s.rip + 4)
  | 25 => ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip + 4)
  | 26 => s.setRipChecked (s.rip + 2#64 + back)
  | 27 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")


abbrev stepEffect := stepEffectWith backDelta byteDelta

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2500
set_option maxHeartbeats 400000
private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  have op : instructions[0]! = ⟨.mov .d (.reg .rcx) (.imm 1024), 5⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .q (.reg .r8) (.imm (-1)), 7⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 0), 4⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rcx 0 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.jcc .e 77, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rax s.regs.r8 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.jcc .e 59, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rax s.regs.rdx 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.jcc .ne 50, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.mov .d (.reg .r9) (.imm 0), 6⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.mov .d (.reg .r10) (.imm 0), 6⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r9 s.regs.rdx 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.jcc .e 24, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, index := some .r9, disp := 8}), 6⟩ := rfl
  rw [op]
  change _ = (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rdi + s.regs.r9 + 8)))).setRip (s.rip + 6)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.movx .zero .d .b .r11 (.mem {base := some .rsi, index := some .r9, disp := 24}), 6⟩ := rfl
  rw [op]
  change _ = (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.rsi + s.regs.r9 + 24)))).setRip (s.rip + 6)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.bin .xor .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  change _ = logic s .rax (s.regs.rax ^^^ s.regs.r11)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.bin .or .q (.reg .r10) (.reg .rax), 3⟩ := rfl
  rw [op]
  change _ = logic s .r10 (s.regs.r10 ||| s.regs.rax)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_imm _ _ _ _ running]
  rfl

private theorem jump20 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel v), 2⟩ s = stepEffectWith u v s 20 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = stepEffect s 20 := by
  have op : instructions[20]! = ⟨.jmp (.rel byteDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump20 s backDelta byteDelta running)

private theorem site21 (s : Cpu) (running : s.ms = none) :
    step instructions[21]! s = stepEffect s 21 := by
  have op : instructions[21]! = ⟨.bin .cmp .q (.reg .r10) (.imm 0), 4⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r10 0 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site22 (s : Cpu) (running : s.ms = none) :
    step instructions[22]! s = stepEffect s 22 := by
  have op : instructions[22]! = ⟨.jcc .ne 3, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site23 (s : Cpu) (running : s.ms = none) :
    step instructions[23]! s = stepEffect s 23 := by
  have op : instructions[23]! = ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_store _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site24 (s : Cpu) (running : s.ms = none) :
    step instructions[24]! s = stepEffect s 24 := by
  have op : instructions[24]! = ⟨.bin .add .q (.reg .rsi) (.imm 56), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_imm _ _ _ _ running]
  rfl

private theorem site25 (s : Cpu) (running : s.ms = none) :
    step instructions[25]! s = stepEffect s 25 := by
  have op : instructions[25]! = ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem jump26 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel u), 2⟩ s = stepEffectWith u v s 26 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site26 (s : Cpu) (running : s.ms = none) :
    step instructions[26]! s = stepEffect s 26 := by
  have op : instructions[26]! = ⟨.jmp (.rel backDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump26 s backDelta byteDelta running)

private theorem site27 (s : Cpu) (running : s.ms = none) :
    step instructions[27]! s = stepEffect s 27 := by
  have op : instructions[27]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem site28 (s : Cpu) (running : s.ms = none) :
    step instructions[28]! s = stepEffect s 28 := by
  have op : instructions[28]! = ⟨.ret, 1⟩ := rfl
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


theorem instruction_effect (i : Fin 29) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site21 s running
  · exact site22 s running
  · exact site23 s running
  · exact site24 s running
  · exact site25 s running
  · exact site26 s running
  · exact site27 s running
  · exact site28 s running

end Libp2p.PromiseKeep.X86_64
