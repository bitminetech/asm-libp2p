import Proofs.VarintPutX86_64
import Models.TopicFindX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.TopicFind.X86_64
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
  | 0 => load s .r8 (s.regs.rdi + 1344) 7
  | 1 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.rdi)).setRip (s.rip + 3)
  | 2 => load s .r9 (s.regs.rdi + 1352) 7
  | 3 => load s .r10 s.regs.rsi 3
  | 4 => ((s.setFlags (Flags.add .q s.regs.r10 8 s.flags)).setReg .q .r10 (s.regs.r10 + 8)).setRip (s.rip + 4)
  | 5 => zero s .rdi 2
  | 6 => cmp s .q s.regs.rdi s.regs.r9 3
  | 7 => branch s .e 57
  | 8 => load s .rax (s.regs.r8 + 16) 4
  | 9 => ((s.setFlags (Flags.add .q s.regs.rax 8 s.flags)).setReg .q .rax (s.regs.rax + 8)).setRip (s.rip + 4)
  | 10 => ShellSize.X86_64.multiplied s .rax s.regs.rax (s.mem.readSize .q s.regs.r8) 4
  | 11 => cmp s .q s.regs.rax s.regs.r10 3
  | 12 => branch s .ne 28
  | 13 => zero s .rcx 2
  | 14 => cmp s .q s.regs.rcx s.regs.r10 3
  | 15 => branch s .e 40
  | 16 => (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rsi + s.regs.rcx + 8)))).setRip (s.rip + 5)
  | 17 => (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.r8 + s.regs.rcx + 24)))).setRip (s.rip + 6)
  | 18 => cmp s .q s.regs.rax s.regs.r11 3
  | 19 => branch s .ne 5
  | 20 => ((s.setFlags (Flags.inc .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx + 1)).setRip (s.rip + 3)
  | 21 => s.setRipChecked (s.rip + 2#64 + innerBack)
  | 22 => ((s.setFlags (Flags.add .q s.regs.r8 456 s.flags)).setReg .q .r8 (s.regs.r8 + 456)).setRip (s.rip + 7)
  | 23 => ((s.setFlags (Flags.inc .q s.regs.rdi s.flags)).setReg .q .rdi (s.regs.rdi + 1)).setRip (s.rip + 3)
  | 24 => s.setRipChecked (s.rip + 2#64 + outerBack)
  | 25 => (s.setReg .q .rdi sentinel).setRip (s.rip + 7)
  | 26 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rdi} : Cpu).setRip (s.rip + 3)
  | 27 => zero s .rax 2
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
  have op : instructions[0]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1344}), 7⟩ := rfl
  rw [op]
  change _ = load s .r8 (s.regs.rdi + 1344) 7
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rdi s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.rdi)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1352}), 7⟩ := rfl
  rw [op]
  change _ = load s .r9 (s.regs.rdi + 1352) 7
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  change _ = load s .r10 s.regs.rsi 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.bin .add .q (.reg .r10) (.imm 8), 4⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.add .q s.regs.r10 8 s.flags)).setReg .q .r10 (s.regs.r10 + 8)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.bin .xor .d (.reg .rdi) (.reg .rdi), 2⟩ := rfl
  rw [op]
  change _ = zero s .rdi 2
  exact ShellSize.X86_64.zero_reg32 s .rdi 2 running

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rdi s.regs.r9 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.jcc .e 57, 2⟩ := rfl
  rw [op]
  change _ = branch s .e 57
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r8, disp := 16}), 4⟩ := rfl
  rw [op]
  change _ = load s .rax (s.regs.r8 + 16) 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.bin .add .q (.reg .rax) (.imm 8), 4⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.add .q s.regs.rax 8 s.flags)).setReg .q .rax (s.regs.rax + 8)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.imulr .q .rax (.mem {base := some .r8}) none, 4⟩ := rfl
  rw [op]
  change _ = ShellSize.X86_64.multiplied s .rax s.regs.rax (s.mem.readSize .q s.regs.r8) 4
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied]

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rax s.regs.r10 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.jcc .ne 28, 2⟩ := rfl
  rw [op]
  change _ = branch s .ne 28
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := rfl
  rw [op]
  change _ = zero s .rcx 2
  exact ShellSize.X86_64.zero_reg32 s .rcx 2 running

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.bin .cmp .q (.reg .rcx) (.reg .r10), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rcx s.regs.r10 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.jcc .e 40, 2⟩ := rfl
  rw [op]
  change _ = branch s .e 40
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.movx .zero .d .b .rax (.mem {base := some .rsi, index := some .rcx, disp := 8}), 5⟩ := rfl
  rw [op]
  change _ = (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.rsi + s.regs.rcx + 8)))).setRip (s.rip + 5)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.movx .zero .d .b .r11 (.mem {base := some .r8, index := some .rcx, disp := 24}), 6⟩ := rfl
  rw [op]
  change _ = (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b (s.regs.r8 + s.regs.rcx + 24)))).setRip (s.rip + 6)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rax s.regs.r11 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.jcc .ne 5, 2⟩ := rfl
  rw [op]
  change _ = branch s .ne 5
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = stepEffect s 20 := by
  have op : instructions[20]! = ⟨.un .inc .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.inc .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx + 1)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem jump21 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel u), 2⟩ s = stepEffectWith u v s 21 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site21 (s : Cpu) (running : s.ms = none) :
    step instructions[21]! s = stepEffect s 21 := by
  have op : instructions[21]! = ⟨.jmp (.rel innerBack), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump21 s innerBack outerBack running)

private theorem site22 (s : Cpu) (running : s.ms = none) :
    step instructions[22]! s = stepEffect s 22 := by
  have op : instructions[22]! = ⟨.bin .add .q (.reg .r8) (.imm 456), 7⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.add .q s.regs.r8 456 s.flags)).setReg .q .r8 (s.regs.r8 + 456)).setRip (s.rip + 7)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site23 (s : Cpu) (running : s.ms = none) :
    step instructions[23]! s = stepEffect s 23 := by
  have op : instructions[23]! = ⟨.un .inc .q (.reg .rdi), 3⟩ := rfl
  rw [op]
  change _ = ((s.setFlags (Flags.inc .q s.regs.rdi s.flags)).setReg .q .rdi (s.regs.rdi + 1)).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem jump24 (s : Cpu) (u v : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel v), 2⟩ s = stepEffectWith u v s 24 :=
  ShellAddress.X86_64.jump s _ 2 running

private theorem site24 (s : Cpu) (running : s.ms = none) :
    step instructions[24]! s = stepEffect s 24 := by
  have op : instructions[24]! = ⟨.jmp (.rel outerBack), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump24 s innerBack outerBack running)

private theorem site25 (s : Cpu) (running : s.ms = none) :
    step instructions[25]! s = stepEffect s 25 := by
  have op : instructions[25]! = ⟨.mov .q (.reg .rdi) (.imm sentinel), 7⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .rdi sentinel).setRip (s.rip + 7)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site26 (s : Cpu) (running : s.ms = none) :
    step instructions[26]! s = stepEffect s 26 := by
  have op : instructions[26]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .rdi), 3⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rdi} : Cpu).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp, load,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site27 (s : Cpu) (running : s.ms = none) :
    step instructions[27]! s = stepEffect s 27 := by
  have op : instructions[27]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  change _ = zero s .rax 2
  exact ShellSize.X86_64.zero_reg32 s .rax 2 running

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

end Libp2p.TopicFind.X86_64
