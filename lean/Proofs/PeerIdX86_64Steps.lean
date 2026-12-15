import Proofs.VarintPutX86_64
import Models.PeerIdX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellEntryX86_64

namespace Libp2p.PeerId.X86_64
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
  | 0 => load s .rcx s.regs.rdi 3
  | 1 => load s .r8 (s.regs.rdi + 8) 4
  | 2 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.r8 s.flags)).setReg .q .rsi (s.regs.rsi + s.regs.r8)).setRip (s.rip + 3)
  | 3 => ({s with mem := s.mem.write (s.regs.rdx + 8) 0} : Cpu).setRip (s.rip + 4)
  | 4 => (s.setReg .q .r8 (s.regs.rcx + 4)).setRip (s.rip + 4)
  | 5 => ({s with mem := s.mem.write (s.regs.rdx + 9) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  | 6 => ({s with mem := s.mem.write (s.regs.rdx + 10) 8} : Cpu).setRip (s.rip + 4)
  | 7 => (s.setReg .q .r8 (s.regs.rcx + (-31))).setRip (s.rip + 4)
  | 8 => ({s with mem := s.mem.write (s.regs.rdx + 11) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  | 9 => ({s with mem := s.mem.write (s.regs.rdx + 12) 18} : Cpu).setRip (s.rip + 4)
  | 10 => ({s with mem := s.mem.write (s.regs.rdx + 13) (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip + 3)
  | 11 => (s.setReg .q .r8 (s.regs.rcx + 6)).setRip (s.rip + 4)
  | 12 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r8} : Cpu).setRip (s.rip + 3)
  | 13 => (s.setReg .q .r9 (s.regs.rdx + 14)).setRip (s.rip + 4)
  | 14 => (s.setReg .d .rax 0).setRip (s.rip + 5)
  | 15 => cmp s .q s.regs.rax s.regs.rcx 3
  | 16 => branch s .e 15
  | 17 => (s.setReg .q .r8 ((s.mem.read (s.regs.rsi + s.regs.rax)).setWidth 64)).setRip (s.rip + 5)
  | 18 => ({s with mem := s.mem.write (s.regs.r9 + s.regs.rax) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  | 19 => ((s.setFlags (Flags.add .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax + 1)).setRip (s.rip + 4)
  | 20 => s.setRipChecked (s.rip + 2#64 + back)
  | 21 => zero s .rax 2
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
  have op : instructions[0]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = stepEffect s 1 := by
  have op : instructions[1]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_load _ _ _ _ _ running]
  rfl

private theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = stepEffect s 2 := by
  have op : instructions[2]! = ⟨.bin .add .q (.reg .rsi) (.reg .r8), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_reg _ _ _ _ running]
  rfl

private theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = stepEffect s 3 := by
  have op : instructions[3]! = ⟨.mov .b (.mem {base := some .rdx, disp := 8}) (.imm 0), 4⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.write (s.regs.rdx + 8) 0} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = stepEffect s 4 := by
  have op : instructions[4]! = ⟨.lea .q .r8 {base := some .rcx, disp := 4}, 4⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .r8 (s.regs.rcx + 4)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = stepEffect s 5 := by
  have op : instructions[5]! = ⟨.mov .b (.mem {base := some .rdx, disp := 9}) (.reg .r8), 4⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.write (s.regs.rdx + 9) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = stepEffect s 6 := by
  have op : instructions[6]! = ⟨.mov .b (.mem {base := some .rdx, disp := 10}) (.imm 8), 4⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.write (s.regs.rdx + 10) 8} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = stepEffect s 7 := by
  have op : instructions[7]! = ⟨.lea .q .r8 {base := some .rcx, disp := -31}, 4⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .r8 (s.regs.rcx + (-31))).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = stepEffect s 8 := by
  have op : instructions[8]! = ⟨.mov .b (.mem {base := some .rdx, disp := 11}) (.reg .r8), 4⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.write (s.regs.rdx + 11) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = stepEffect s 9 := by
  have op : instructions[9]! = ⟨.mov .b (.mem {base := some .rdx, disp := 12}) (.imm 18), 4⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.write (s.regs.rdx + 12) 18} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = stepEffect s 10 := by
  have op : instructions[10]! = ⟨.mov .b (.mem {base := some .rdx, disp := 13}) (.reg .rcx), 3⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.write (s.regs.rdx + 13) (s.regs.rcx.truncate 8)} : Cpu).setRip (s.rip + 3)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = stepEffect s 11 := by
  have op : instructions[11]! = ⟨.lea .q .r8 {base := some .rcx, disp := 6}, 4⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .r8 (s.regs.rcx + 6)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = stepEffect s 12 := by
  have op : instructions[12]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_store _ _ _ _ _ running]
  simp [stepEffect, stepEffectWith, load, Regs.get]

private theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = stepEffect s 13 := by
  have op : instructions[13]! = ⟨.lea .q .r9 {base := some .rdx, disp := 14}, 4⟩ := rfl
  rw [op]
  change _ = (s.setReg .q .r9 (s.regs.rdx + 14)).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = stepEffect s 14 := by
  have op : instructions[14]! = ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.mov_imm _ _ _ _ _ running]
  rfl

private theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = stepEffect s 15 := by
  have op : instructions[15]! = ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
  rw [op]
  change _ = cmp s .q s.regs.rax s.regs.rcx 3
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = stepEffect s 16 := by
  have op : instructions[16]! = ⟨.jcc .e 15, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]
  rfl

private theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = stepEffect s 17 := by
  have op : instructions[17]! = ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rax}), 5⟩ := rfl
  rw [op]
  have trunc : ∀ x : BitVec 8, Value.trunc .b (x.setWidth 64) = x.setWidth 64 := by decide +kernel
  change _ = (s.setReg .q .r8 ((s.mem.read (s.regs.rsi + s.regs.rax)).setWidth 64)).setRip (s.rip + 5)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte, Mem.readSize, Mem.readN, Size.bytes, trunc]

private theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = stepEffect s 18 := by
  have op : instructions[18]! = ⟨.mov .b (.mem {base := some .r9, index := some .rax}) (.reg .r8), 4⟩ := rfl
  rw [op]
  change _ = ({s with mem := s.mem.write (s.regs.r9 + s.regs.rax) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, Flags.addResult, Flags.subResult, cmp,
    Value.zext, BitVec.add_assoc, VarintPut.X86_64.write_byte]

private theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = stepEffect s 19 := by
  have op : instructions[19]! = ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.add_imm _ _ _ _ running]
  rfl

private theorem jump_effect (s : Cpu) (back : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel back), 2⟩ s = stepEffectWith back s 20 :=
  ShellAddress.X86_64.jump s back 2 running

private theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = stepEffect s 20 := by
  have op : instructions[20]! = ⟨.jmp (.rel backDelta), 2⟩ := rfl
  exact (congrArg (fun op => step op s) op).trans (jump_effect s _ running)

private theorem site21 (s : Cpu) (running : s.ms = none) :
    step instructions[21]! s = stepEffect s 21 := by
  have op : instructions[21]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.zero_reg32 _ _ _ running]
  rfl

private theorem site22 (s : Cpu) (running : s.ms = none) :
    step instructions[22]! s = stepEffect s 22 := by
  have op : instructions[22]! = ⟨.ret, 1⟩ := rfl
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


theorem instruction_effect (i : Fin 23) (s : Cpu) (running : s.ms = none) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.PeerId.X86_64
