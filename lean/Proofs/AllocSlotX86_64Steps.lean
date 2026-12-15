import X86.Theorems
import Proofs.VarintPutX86_64
import Models.AllocSlotX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.AllocSlot.X86_64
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

def shifted (s : Cpu) (r : GPR) (n : Nat) : Cpu :=
  let v := s.regs.get r
  let next := v >>> n
  { s with regs := s.regs.set r next
           flags := Flags.shiftFlags .shr .q v next n
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

def stepEffectWith (back inner : Val) (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => load s .rcx s.regs.rdi 3
  | 1 => load s .r8 (s.regs.rdi + 8) 4
  | 2 => load s .r9 (s.regs.rdi + 16) 4
  | 3 => cmp s .q s.regs.r8 0 4
  | 4 => branch s .e 72
  | 5 => (s.setReg .q .r10 (s.regs.rsi + s.regs.rcx)).setRip (s.rip + 4)
  | 6 => load s .rax s.regs.r10 3
  | 7 => (s.setReg .q .r11 s.regs.rax).setRip (s.rip + 3)
  | 8 => shifted s .r11 32
  | 9 => cmp s .q s.regs.r11 0 4
  | 10 => branch s .e 9
  | 11 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.r9 s.flags)).setReg .q .rcx (s.regs.rcx + s.regs.r9)).setRip (s.rip + 3)
  | 12 => ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8 - 1)).setRip (s.rip + 4)
  | 13 => s.setRipChecked (s.rip + 2#64 + back)
  | 14 => ((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax + 1)).setRip (s.rip + 4)
  | 15 => (s.setReg .q .r11 4294967296).setRip (s.rip + 10)
  | 16 => logic s .rax (s.regs.rax ||| s.regs.r11)
  | 17 => ({s with mem := s.mem.writeSize .q s.regs.r10 s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 18 => ((s.setFlags (Flags.add .q s.regs.r10 8 s.flags)).setReg .q .r10 (s.regs.r10 + 8)).setRip (s.rip + 4)
  | 19 => ((s.setFlags (Flags.sub .q s.regs.r9 8 s.flags)).setReg .q .r9 (s.regs.r9 - 8)).setRip (s.rip + 4)
  | 20 => cmp s .q s.regs.r9 0 4
  | 21 => branch s .e 14
  | 22 => ({s with mem := s.mem.writeSize .q s.regs.r10 0} : Cpu).setRip (s.rip + 7)
  | 23 => s.setRipChecked (s.rip + 2#64 + inner)
  | 24 => (s.setReg .d .rcx 0).setRip (s.rip + 5)
  | 25 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rcx} : Cpu).setRip (s.rip + 3)
  | 26 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")


abbrev stepEffect := stepEffectWith backDelta clearDelta

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2500
set_option maxHeartbeats 400000
private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  have op : instructions[0]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 16}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.bin .cmp .q (.reg .r8) (.imm 0), 4⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r8 0 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.jcc .e 72, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.lea .q .r10 {base := some .rsi, index := some .rcx}, 4⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .r10 (s.regs.rsi + s.regs.rcx)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r10}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .r11 s.regs.rax).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.shift .shr .q (.reg .r11) (.imm8 32), 4⟩ := rfl
  rw [op]
  rw [X86.step_shift_reg_nonzero .shr .q .r11 _ running (by decide)]
  simp [stepEffect,stepEffectWith,shifted,Cpu.getReg,Value.writeView,ShellSize.X86_64.trunc_quad,Flags.shiftCount,Regs.get]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r11 0 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.jcc .e 9, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.bin .add .q (.reg .rcx) (.reg .r9), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_reg _ _ _ _ running]
  rfl

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8 - 1)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem jump13 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel u), 2⟩ s = stepEffectWith u v s 13 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.jmp (.rel backDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump13 s backDelta clearDelta running)

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_imm _ _ _ _ running]
  rfl

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.mov .q (.reg .r11) (.imm 4294967296), 10⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.bin .or .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  change _ = logic s .rax (s.regs.rax ||| s.regs.r11)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.mov .q (.mem {base := some .r10}) (.reg .rax), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_store _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.bin .add .q (.reg .r10) (.imm 8), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_imm _ _ _ _ running]
  rfl

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.bin .sub .q (.reg .r9) (.imm 8), 4⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.sub .q s.regs.r9 8 s.flags)).setReg .q .r9 (s.regs.r9 - 8)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = stepEffect s 20 := by
  have op : instructions[20]! = ⟨.bin .cmp .q (.reg .r9) (.imm 0), 4⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r9 0 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site21 (s : Cpu) (running : s.ms = none) :
    step instructions[21]! s = stepEffect s 21 := by
  have op : instructions[21]! = ⟨.jcc .e 14, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site22 (s : Cpu) (running : s.ms = none) :
    step instructions[22]! s = stepEffect s 22 := by
  have op : instructions[22]! = ⟨.mov .q (.mem {base := some .r10}) (.imm 0), 7⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.writeSize .q s.regs.r10 0} : Cpu).setRip (s.rip + 7)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, logic,
    Value.zext, ShellSize.X86_64.trunc_quad, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem jump23 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel v), 2⟩ s = stepEffectWith u v s 23 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site23 (s : Cpu) (running : s.ms = none) :
    step instructions[23]! s = stepEffect s 23 := by
  have op : instructions[23]! = ⟨.jmp (.rel clearDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump23 s backDelta clearDelta running)

private theorem site24 (s : Cpu) (running : s.ms = none) :
    step instructions[24]! s = stepEffect s 24 := by
  have op : instructions[24]! = ⟨.mov .d (.reg .rcx) (.imm 0), 5⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site25 (s : Cpu) (running : s.ms = none) :
    step instructions[25]! s = stepEffect s 25 := by
  have op : instructions[25]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_store _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site26 (s : Cpu) (running : s.ms = none) :
    step instructions[26]! s = stepEffect s 26 := by
  have op : instructions[26]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem site27 (s : Cpu) (running : s.ms = none) :
    step instructions[27]! s = stepEffect s 27 := by
  have op : instructions[27]! = ⟨.ret, 1⟩ := rfl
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


theorem instruction_effect (i : Fin 28) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.AllocSlot.X86_64
