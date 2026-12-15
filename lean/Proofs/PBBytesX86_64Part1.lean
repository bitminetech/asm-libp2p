import Proofs.PBBytesX86_64Effects
namespace Libp2p.PBBytes.X86_64
open X86
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have op : instructions[20]! = ⟨.bin .or .q (.reg .r9) (.imm 128), 7⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  have op : instructions[21]! = ⟨.mov .b (.mem {base := some .r8}) (.reg .r9), 3⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect, effectWith]

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  have op : instructions[22]! = ⟨.un .inc .q (.reg .r8), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  have op : instructions[23]! = ⟨.shift .shr .q (.reg .rax) (.imm8 7), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

private theorem back24 (s : Cpu) (v w : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel v), 2⟩ s = effectWith v w 24 s :=
  ShellAddress.X86_64.jump s v 2 running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  have op : instructions[24]! = ⟨.jmp (.rel (-30)), 2⟩ := rfl
  rw [op]
  exact back24 s (-30) (-23) running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  have op : instructions[25]! = ⟨.mov .b (.mem {base := some .r8}) (.reg .rax), 3⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect, effectWith]

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  have op : instructions[26]! = ⟨.un .inc .q (.reg .r8), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  have op : instructions[27]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  have op : instructions[28]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  have op : instructions[29]! = ⟨.jcc .e 18, 2⟩ := rfl
  rw [op]
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  have op : instructions[30]! = ⟨.movx .zero .d .b .r9 (.mem {base := some .rsi}), 4⟩ := rfl
  rw [op]
  have trunc : ∀ x : BitVec 8, Value.trunc .b (x.setWidth 64) = x.setWidth 64 := by decide +kernel
  simp [step,Cpu.stopped,running,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,
    Ea.addr,Ea.offset,Regs.get,Scale.toVal,Value.zext,Mem.readSize,Mem.readN,Size.bytes,trunc,effect,effectWith]

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  have op : instructions[31]! = ⟨.mov .b (.mem {base := some .r8}) (.reg .r9), 3⟩ := rfl
  rw [op]
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
    Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect, effectWith]

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  have op : instructions[32]! = ⟨.un .inc .q (.reg .rsi), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  have op : instructions[33]! = ⟨.un .inc .q (.reg .r8), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  have op : instructions[34]! = ⟨.un .dec .q (.reg .rax), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

private theorem back35 (s : Cpu) (v w : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel w), 2⟩ s = effectWith v w 35 s :=
  ShellAddress.X86_64.jump s w 2 running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  have op : instructions[35]! = ⟨.jmp (.rel (-23)), 2⟩ := rfl
  rw [op]
  exact back35 s (-30) (-23) running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  have op : instructions[36]! = ⟨.bin .sub .q (.reg .r8) (.reg .rdx), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  have op : instructions[37]! = ⟨.mov .q (.mem {base := some .rcx}) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  have op : instructions[38]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  check_pb_bytes_step

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[39]! s = effect 39 s := by
  have instr : instructions[39]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

end Libp2p.PBBytes.X86_64
