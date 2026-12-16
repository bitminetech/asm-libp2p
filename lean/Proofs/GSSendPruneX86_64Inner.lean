import Proofs.GSSendPruneX86_64Effects
namespace Libp2p.GSSendPrune.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site62 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[62]! s = effect 62 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site63 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 48}), 4⟩ := rfl
    change step instructions[63]! s = effect 63 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site64 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ := rfl
    change step instructions[64]! s = effect 64 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site65 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 16}), 4⟩ := rfl
    change step instructions[65]! s = effect 65 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site66 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[66]! s = effect 66 s := by
    have op : instructions[66]! = ⟨.bin .add .q (.reg .rcx) (.imm 32), 4⟩ := rfl
    change step instructions[66]! s = effect 66 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site67 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[67]! s = effect 67 s := by
    have op : instructions[67]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    change step instructions[67]! s = effect 67 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site68 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[68]! s = effect 68 s := by
    have op : instructions[68]! = ⟨.jcc .e (21), 2⟩ := rfl
    change step instructions[68]! s = effect 68 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site69 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[69]! s = effect 69 s := by
    have op : instructions[69]! = ⟨.movx .zero .d .b .r8 (.mem {base := some .rcx}), 4⟩ := rfl
    change step instructions[69]! s = effect 69 s
    rw [op]
    have trunc : ∀ x : BitVec 8, Value.trunc .b (x.setWidth 64) = x.setWidth 64 := by decide +kernel
    simp [step,Cpu.stopped,running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,
      Ea.addr,Ea.offset,Regs.get,Scale.toVal,Value.zext,Mem.readSize,Mem.readN,Size.bytes,trunc,effect,regular]

theorem site70 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[70]! s = effect 70 s := by
    have op : instructions[70]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .r8), 3⟩ := rfl
    change step instructions[70]! s = effect 70 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site71 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[71]! s = effect 71 s := by
    have op : instructions[71]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[71]! s = effect 71 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site72 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[72]! s = effect 72 s := by
    have op : instructions[72]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[72]! s = effect 72 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site73 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[73]! s = effect 73 s := by
    have op : instructions[73]! = ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩ := rfl
    change step instructions[73]! s = effect 73 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump74 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-26)), 2⟩ s = s.setRipChecked (s.rip+2+(-26)) := by
  check_gs_send_prune_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp74 : instructions[74]! = ⟨.jmp (.rel (-26)), 2⟩ := by
  decide +kernel

private theorem jumpEffect74 (s : Cpu) :
    effect 74 s = jump26 s := by simp [effect]

theorem site74 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[74]! s = effect 74 s := by
  rw [jumpOp74,jumpEffect74]
  exact shortJump74 s running

theorem site75 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[75]! s = effect 75 s := by
    have op : instructions[75]! = ⟨.mov .b (.mem {base := some .rdx}) (.imm 24), 3⟩ := rfl
    change step instructions[75]! s = effect 75 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site76 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[76]! s = effect 76 s := by
    have op : instructions[76]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[76]! s = effect 76 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site77 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[77]! s = effect 77 s := by
    have op : instructions[77]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 64}), 4⟩ := rfl
    change step instructions[77]! s = effect 77 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site78 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[78]! s = effect 78 s := by
    have op : instructions[78]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩ := rfl
    change step instructions[78]! s = effect 78 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site79 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[79]! s = effect 79 s := by
    have op : instructions[79]! = ⟨.jcc .b (21), 2⟩ := rfl
    change step instructions[79]! s = effect 79 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site80 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[80]! s = effect 80 s := by
    have op : instructions[80]! = ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    change step instructions[80]! s = effect 80 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
theorem site81 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[81]! s = effect 81 s := by
    have op : instructions[81]! = ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩ := rfl
    change step instructions[81]! s = effect 81 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site82 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[82]! s = effect 82 s := by
    have op : instructions[82]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rax), 2⟩ := rfl
    change step instructions[82]! s = effect 82 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site83 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[83]! s = effect 83 s := by
    have op : instructions[83]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[83]! s = effect 83 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site84 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[84]! s = effect 84 s := by
    have op : instructions[84]! = ⟨.shift .shr .q (.reg .rcx) (.imm8 7), 4⟩ := rfl
    change step instructions[84]! s = effect 84 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump85 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-30)), 2⟩ s = s.setRipChecked (s.rip+2+(-30)) := by
  check_gs_send_prune_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp85 : instructions[85]! = ⟨.jmp (.rel (-30)), 2⟩ := by
  decide +kernel

private theorem jumpEffect85 (s : Cpu) :
    effect 85 s = jump30 s := by simp [effect]

theorem site85 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[85]! s = effect 85 s := by
  rw [jumpOp85,jumpEffect85]
  exact shortJump85 s running

theorem site86 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[86]! s = effect 86 s := by
    have op : instructions[86]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩ := rfl
    change step instructions[86]! s = effect 86 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site87 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[87]! s = effect 87 s := by
    have op : instructions[87]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[87]! s = effect 87 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site88 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[88]! s = effect 88 s := by
    have op : instructions[88]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
    change step instructions[88]! s = effect 88 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site89 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[89]! s = effect 89 s := by
    have op : instructions[89]! = ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rcx), 4⟩ := rfl
    change step instructions[89]! s = effect 89 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site90 (s : Cpu) (running : s.ms = none) (release : canonical (s.rip + 5 - 2094) = true)
    : X86.step instructions[90]! s = effect 90 s := by
    have op : instructions[90]! = ⟨.call (.rel (-2094)), 5⟩ := rfl
    change step instructions[90]! s = effect 90 s
    rw [op]
    have passed := release
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site91 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[91]! s = effect 91 s := by
    have op : instructions[91]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    change step instructions[91]! s = effect 91 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site92 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[92]! s = effect 92 s := by
    have op : instructions[92]! = ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ := rfl
    change step instructions[92]! s = effect 92 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site93 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[93]! s = effect 93 s := by
    have op : instructions[93]! = ⟨.ret, 1⟩ := rfl
    change step instructions[93]! s = effect 93 s
    rw [op]
    have passed := returning
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]


end Libp2p.GSSendPrune.X86_64
