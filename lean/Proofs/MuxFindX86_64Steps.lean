import Proofs.VarintPutX86_64
import Models.MuxFindX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.MuxFind.X86_64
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

def stepEffectWith (back : Val) (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => load s .r10 (s.regs.rdi + 1312) 7
  | 1 => load s .rcx s.regs.rsi 3
  | 2 => load s .r8 (s.regs.rsi + 8) 4
  | 3 => load s .r9 (s.regs.rsi + 16) 4
  | 4 => cmp s .q s.regs.rcx sentinel 4
  | 5 => branch s .e 41
  | 6 => ShellSize.X86_64.multiplied s .rax s.regs.rcx 368 7
  | 7 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r10 s.flags)).setReg .q .rax (s.regs.rax + s.regs.r10)).setRip (s.rip + 3)
  | 8 => load s .r11 (s.regs.rdi + s.regs.rax + 16) 5
  | 9 => cmp s .q s.regs.r11 s.regs.r8 3
  | 10 => branch s .ne 14
  | 11 => load s .r11 (s.regs.rdi + s.regs.rax + 24) 5
  | 12 =>
    let out := s.regs.r11 &&& 1#64
    ((s.undefBit.2.setFlags (Flags.logic .q out s.undefBit.1 s.flags)).setReg .q .r11 out).setRip (s.rip + 4)
  | 13 => cmp s .q s.regs.r11 s.regs.r9 3
  | 14 => branch s .e 12
  | 15 => load s .rcx (s.regs.rdi + s.regs.rax + 112) 5
  | 16 => s.setRipChecked (s.rip + 2#64 + back)
  | 17 => (s.setReg .d .rax 0).setRip (s.rip + 5)
  | 18 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 19 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")


abbrev stepEffect := stepEffectWith backDelta

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2500
set_option maxHeartbeats 400000
private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  have op : instructions[0]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 1312}), 7⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.bin .cmp .q (.reg .rcx) (.imm sentinel), 4⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rcx sentinel 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.jcc .e 41, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.imulr .q .rax (.reg .rcx) (some 368), 7⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]
  rfl

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_reg _ _ _ _ running]
  rfl

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, index := some .rax, disp := 16}), 5⟩ := rfl
  rw [op]
  change _ = load s .r11 (s.regs.rdi + s.regs.rax + 16) 5
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.bin .cmp .q (.reg .r11) (.reg .r8), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r11 s.regs.r8 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.jcc .ne 14, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, index := some .rax, disp := 24}), 5⟩ := rfl
  rw [op]
  change _ = load s .r11 (s.regs.rdi + s.regs.rax + 24) 5
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.bin .and .q (.reg .r11) (.imm 1), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.and_imm _ _ _ _ running]
  rfl

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.r11 s.regs.r9 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.jcc .e 12, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, index := some .rax, disp := 112}), 5⟩ := rfl
  rw [op]
  change _ = load s .rcx (s.regs.rdi + s.regs.rax + 112) 5
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem jump_effect (s : Cpu) (back : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel back), 2⟩ s = stepEffectWith back s 16 :=
  ShellAddress.X86_64.jump s back 2 running

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.jmp (.rel backDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump_effect s _ running)

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_store _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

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

end Libp2p.MuxFind.X86_64
