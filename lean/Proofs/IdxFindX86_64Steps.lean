import Proofs.VarintPutX86_64
import Models.IdxFindX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.IdxFind.X86_64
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

def stepEffectWith (innerBack outerBack : Val) (s : Cpu) (i : Nat) : Cpu :=
  match i with
  | 0 => load s .r9 (s.regs.rsi + 32) 4
  | 1 => load s .r8 s.regs.rsi 3
  | 2 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.rdi)).setRip (s.rip + 3)
  | 3 => (s.setReg .d .r10 (s.mem.readSize .d (s.regs.r8 + s.regs.r9 * 4))).setRip (s.rip + 4)
  | 4 => let (af, next) := s.undefBit; (next.setFlags (Flags.logic .q s.regs.r10 af s.flags)).setRip (s.rip + 3)
  | 5 => branch s .e 71
  | 6 => ((s.setFlags (Flags.dec .q s.regs.r10 s.flags)).setReg .q .r10 (s.regs.r10 - 1)).setRip (s.rip + 3)
  | 7 => load s .r8 (s.regs.rsi + 24) 4
  | 8 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.r10 4
  | 9 => ((s.setFlags (Flags.add .q s.regs.r8 (s.mem.readSize .q (s.regs.rsi + 16)) s.flags)).setReg .q .r8 (s.regs.r8 + s.mem.readSize .q (s.regs.rsi + 16))).setRip (s.rip + 4)
  | 10 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.rdi)).setRip (s.rip + 3)
  | 11 => load s .rax s.regs.r8 3
  | 12 => cmp s .q s.regs.rax (s.mem.readSize .q (s.regs.rsi + 40)) 4
  | 13 => branch s .ne 29
  | 14 => zero s .rcx 2
  | 15 => cmp s .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi + 40)) 4
  | 16 => branch s .e 43
  | 17 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rsi + s.regs.rcx + 48)))).setRip (s.rip + 5)
  | 18 => (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.r8 + s.regs.rcx + 8)))).setRip (s.rip + 6)
  | 19 => cmp s .q s.regs.rax s.regs.r11 3
  | 20 => branch s .ne 5
  | 21 => ((s.setFlags (Flags.inc .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx + 1)).setRip (s.rip + 3)
  | 22 => s.setRipChecked (s.rip + 2#64 + innerBack)
  | 23 => ((s.setFlags (Flags.inc .q s.regs.r9 s.flags)).setReg .q .r9 (s.regs.r9 + 1)).setRip (s.rip + 3)
  | 24 => zero s .rax 2
  | 25 => cmp s .q s.regs.r9 (s.mem.readSize .q (s.regs.rsi + 8)) 4
  | 26 => (s.setReg .q .r9 (if Cc.eval .e s.flags then s.regs.rax else s.regs.r9)).setRip (s.rip + 4)
  | 27 => s.setRipChecked (s.rip + 2#64 + outerBack)
  | 28 => (s.setReg .q .r10 sentinel).setRip (s.rip + 7)
  | 29 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r10} : Cpu).setRip (s.rip + 3)
  | 30 => zero s .rax 2
  | _ =>
    let target := s.mem.readSize .q s.regs.rsp
    if canonical target then (s.setReg .q .rsp (s.regs.rsp + 8)).setRip target
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)")



abbrev stepEffect := stepEffectWith innerBack outerBack

set_option linter.unusedSimpArgs false
set_option maxRecDepth 3400
set_option maxHeartbeats 600000

private theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = stepEffect s 0 := by
  have op : instructions[0]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 32}), 4⟩ := rfl
  rw [op]
  change _ = (load s .r9 (s.regs.rsi + 32) 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  change _ = (load s .r8 s.regs.rsi 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
  rw [op]
  change _ = (((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.rdi)).setRip (s.rip + 3))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.mov .d (.reg .r10) (.mem {base := some .r8, index := some .r9, scale := .s4}), 4⟩ := rfl
  rw [op]
  change _ = ((s.setReg .d .r10 (s.mem.readSize .d (s.regs.r8 + s.regs.r9 * 4))).setRip (s.rip + 4))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.test_zero _ _ _ running]
  rfl

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.jcc .e 71, 2⟩ := rfl
  rw [op]
  change _ = (branch s .e 71)
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.un .dec .q (.reg .r10), 3⟩ := rfl
  rw [op]
  change _ = (((s.setFlags (Flags.dec .q s.regs.r10 s.flags)).setReg .q .r10 (s.regs.r10 - 1)).setRip (s.rip + 3))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl
  rw [op]
  change _ = (load s .r8 (s.regs.rsi + 24) 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.imulr .q .r8 (.reg .r10) none, 4⟩ := rfl
  rw [op]
  change _ = (ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.r10 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.bin .add .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
  rw [op]
  change _ = (((s.setFlags (Flags.add .q s.regs.r8 (s.mem.readSize .q (s.regs.rsi + 16)) s.flags)).setReg .q .r8 (s.regs.r8 + s.mem.readSize .q (s.regs.rsi + 16))).setRip (s.rip + 4))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
  rw [op]
  change _ = (((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.rdi)).setRip (s.rip + 3))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r8}), 3⟩ := rfl
  rw [op]
  change _ = (load s .rax s.regs.r8 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
  rw [op]
  change _ = (cmp s .q s.regs.rax (s.mem.readSize .q (s.regs.rsi + 40)) 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.jcc .ne 29, 2⟩ := rfl
  rw [op]
  change _ = (branch s .ne 29)
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := rfl
  rw [op]
  change _ = (zero s .rcx 2)
  exact ShellSize.X86_64.zero_reg32 s .rcx 2 running

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
  rw [op]
  change _ = (cmp s .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi + 40)) 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.jcc .e 43, 2⟩ := rfl
  rw [op]
  change _ = (branch s .e 43)
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .rcx, disp := 48}), 5⟩ := rfl
  rw [op]
  change _ = ((s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rsi + s.regs.rcx + 48)))).setRip (s.rip + 5))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.movx .zero .d .b .r11 (.mem {base := some .r8, index := some .rcx, disp := 8}), 6⟩ := rfl
  rw [op]
  change _ = ((s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.r8 + s.regs.rcx + 8)))).setRip (s.rip + 6))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  change _ = (cmp s .q s.regs.rax s.regs.r11 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = stepEffect s 20 := by
  have op : instructions[20]! = ⟨.jcc .ne 5, 2⟩ := rfl
  rw [op]
  change _ = (branch s .ne 5)
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site21 (s : Cpu) (running : s.ms = none) :
    step instructions[21]! s = stepEffect s 21 := by
  have op : instructions[21]! = ⟨.un .inc .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  change _ = (((s.setFlags (Flags.inc .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx + 1)).setRip (s.rip + 3))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem jump22 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel u), 2⟩ s = stepEffectWith u v s 22 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site22 (s : Cpu) (running : s.ms = none) :
    step instructions[22]! s = stepEffect s 22 := by
  have op : instructions[22]! = ⟨.jmp (.rel innerBack), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump22 s innerBack outerBack running)

private theorem site23 (s : Cpu) (running : s.ms = none) :
    step instructions[23]! s = stepEffect s 23 := by
  have op : instructions[23]! = ⟨.un .inc .q (.reg .r9), 3⟩ := rfl
  rw [op]
  change _ = (((s.setFlags (Flags.inc .q s.regs.r9 s.flags)).setReg .q .r9 (s.regs.r9 + 1)).setRip (s.rip + 3))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site24 (s : Cpu) (running : s.ms = none) :
    step instructions[24]! s = stepEffect s 24 := by
  have op : instructions[24]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  change _ = (zero s .rax 2)
  exact ShellSize.X86_64.zero_reg32 s .rax 2 running

private theorem site25 (s : Cpu) (running : s.ms = none) :
    step instructions[25]! s = stepEffect s 25 := by
  have op : instructions[25]! = ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
  rw [op]
  change _ = (cmp s .q s.regs.r9 (s.mem.readSize .q (s.regs.rsi + 8)) 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site26 (s : Cpu) (running : s.ms = none) :
    step instructions[26]! s = stepEffect s 26 := by
  have op : instructions[26]! = ⟨.cmov .e .q .r9 (.reg .rax), 4⟩ := rfl
  rw [op]
  change _ = ((s.setReg .q .r9 (if Cc.eval .e s.flags then s.regs.rax else s.regs.r9)).setRip (s.rip + 4))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.shiftCount,
    Flags.addResult, Flags.subResult, cmp, BitVec.add_assoc]

private theorem jump27 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel v), 2⟩ s = stepEffectWith u v s 27 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site27 (s : Cpu) (running : s.ms = none) :
    step instructions[27]! s = stepEffect s 27 := by
  have op : instructions[27]! = ⟨.jmp (.rel outerBack), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump27 s innerBack outerBack running)

private theorem site28 (s : Cpu) (running : s.ms = none) :
    step instructions[28]! s = stepEffect s 28 := by
  have op : instructions[28]! = ⟨.mov .q (.reg .r10) (.imm sentinel), 7⟩ := rfl
  rw [op]
  change _ = ((s.setReg .q .r10 sentinel).setRip (s.rip + 7))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site29 (s : Cpu) (running : s.ms = none) :
    step instructions[29]! s = stepEffect s 29 := by
  have op : instructions[29]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .r10), 3⟩ := rfl
  rw [op]
  change _ = (({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r10} : Cpu).setRip (s.rip + 3))
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site30 (s : Cpu) (running : s.ms = none) :
    step instructions[30]! s = stepEffect s 30 := by
  have op : instructions[30]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  change _ = (zero s .rax 2)
  exact ShellSize.X86_64.zero_reg32 s .rax 2 running

private theorem site31 (s : Cpu) (running : s.ms = none) :
    step instructions[31]! s = stepEffect s 31 := by
  have op : instructions[31]! = ⟨.ret, 1⟩ := rfl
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

theorem instruction_effect (i : Fin 32) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact site29 s running
  · exact site30 s running
  · exact site31 s running

end Libp2p.IdxFind.X86_64
