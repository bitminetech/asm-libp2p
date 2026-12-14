import Models.IdxAddX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.IdxAdd.X86_64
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

def shiftRight (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a >>> n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shr .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def stepEffectWith (back more wrap : Val) (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => load s .r8 (s.regs.rsi + 16) 4
  | 1 => load s .rax (s.regs.rsi + 8) 4
  | 2 => load s .rsi s.regs.rsi 3
  | 3 => zero s .rdx 2
  | 4 => (s.setReg .d .rcx 64).setRip (s.rip + 5)
  | 5 => (s.setReg .q .r9 s.regs.rax).setRip (s.rip + 3)
  | 6 => shiftRight s .r9 s.regs.r9 63 4
  | 7 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.rax s.flags)).setReg .q .rax
      (s.regs.rax + s.regs.rax)).setRip (s.rip + 3)
  | 8 => (s.setReg .q .rdx (s.regs.r9 + s.regs.rdx * 2)).setRip (s.rip + 4)
  | 9 => (s.setReg .q .r9 s.regs.rdx).setRip (s.rip + 3)
  | 10 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rsi s.flags)).setReg .q .r9
      (s.regs.r9 - s.regs.rsi)).setRip (s.rip + 3)
  | 11 => (s.setReg .q .rdx (if Cc.eval .ae s.flags then s.regs.r9 else s.regs.rdx)).setRip (s.rip + 4)
  | 12 => ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip + 3)
  | 13 => branch s .ne back
  | 14 => ((s.setFlags (Flags.inc .d (Value.trunc .d s.regs.r8) s.flags)).setReg .d .r8
      (Value.trunc .d (Value.trunc .d s.regs.r8 + 1))).setRip (s.rip + 3)
  | 15 => cmp s .d (s.mem.readSize .d (s.regs.rdi + s.regs.rdx * 4)) (Value.trunc .d 0) 4
  | 16 => branch s .e 12
  | 17 => ((s.setFlags (Flags.inc .q s.regs.rdx s.flags)).setReg .q .rdx (s.regs.rdx + 1)).setRip (s.rip + 3)
  | 18 => cmp s .q s.regs.rdx s.regs.rsi 3
  | 19 => branch s .b more
  | 20 => zero s .rdx 2
  | 21 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + wrap)
  | 22 => ({s with mem := s.mem.writeSize .d (s.regs.rdi + s.regs.rdx * 4) (Value.trunc .d s.regs.r8)} : Cpu).setRip (s.rip + 4)
  | 23 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")


abbrev stepEffect := stepEffectWith backDelta moreDelta wrapDelta

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2500
set_option maxHeartbeats 400000
private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  have op : instructions[0]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  exact congrArg (fun a => (s.setReg .q .rsi (s.mem.readSize .q a)).setRip (s.rip + 3))
    (BitVec.add_zero s.regs.rsi)

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.mov .d (.reg .rcx) (.imm 64), 5⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_reg _ _ _ _ running]
  rfl

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.shift .shr .q (.reg .r9) (.imm8 63), 4⟩ := rfl
  rw [op]
  change _ = shiftRight s .r9 s.regs.r9 63 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.bin .add .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_reg _ _ _ _ running]
  rfl

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.lea .q .rdx {base := some .r9, index := some .rdx, scale := .s2}, 4⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .rdx (s.regs.r9 + s.regs.rdx * 2)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_reg _ _ _ _ running]
  rfl

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.bin .sub .q (.reg .r9) (.reg .rsi), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rsi s.flags)).setReg .q .r9
      (s.regs.r9 - s.regs.rsi)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.cmov .ae .q .rdx (.reg .r9), 4⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .rdx (if Cc.eval .ae s.flags then s.regs.r9 else s.regs.rdx)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.un .dec .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.dec .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.jcc .ne backDelta, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.un .inc .d (.reg .r8), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.inc .d (Value.trunc .d s.regs.r8) s.flags)).setReg .d .r8
      (Value.trunc .d (Value.trunc .d s.regs.r8 + 1))).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.bin .cmp .d (.mem {base := some .rdi, index := some .rdx, scale := .s4}) (.imm 0), 4⟩ := rfl
  rw [op]
  change _ = cmp s .d (s.mem.readSize .d (s.regs.rdi + s.regs.rdx * 4)) (Value.trunc .d 0) 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.jcc .e 12, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.un .inc .q (.reg .rdx), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.inc .q s.regs.rdx s.flags)).setReg .q .rdx (s.regs.rdx + 1)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rdx s.regs.rsi 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.jcc .b moreDelta, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = stepEffect s 20 := by
  have op : instructions[20]! = ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem jump_effect (s : Cpu) (back more wrap : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel wrap), 2⟩ s = stepEffectWith back more wrap s 21 :=
  ShellAddress.X86_64.jump s wrap 2 running

private theorem site21 (s : Cpu) (running : s.ms = none) :
    step instructions[21]! s = stepEffect s 21 := by
  have op : instructions[21]! = ⟨.jmp (.rel wrapDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump_effect s _ _ _ running)

private theorem site22 (s : Cpu) (running : s.ms = none) :
    step instructions[22]! s = stepEffect s 22 := by
  have op : instructions[22]! = ⟨.mov .d (.mem {base := some .rdi, index := some .rdx, scale := .s4}) (.reg .r8), 4⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.writeSize .d (s.regs.rdi + s.regs.rdx * 4) (Value.trunc .d s.regs.r8)} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, shiftRight, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site23 (s : Cpu) (running : s.ms = none) :
    step instructions[23]! s = stepEffect s 23 := by
  have op : instructions[23]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem site24 (s : Cpu) (running : s.ms = none) :
    step instructions[24]! s = stepEffect s 24 := by
  have op : instructions[24]! = ⟨.ret, 1⟩ := rfl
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


theorem instruction_effect (i : Fin 25) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.IdxAdd.X86_64
