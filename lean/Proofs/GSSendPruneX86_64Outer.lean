import Proofs.GSSendPruneX86_64Effects
namespace Libp2p.GSSendPrune.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site31 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ := rfl
    change step instructions[31]! s = effect 31 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.jcc .e (209), 6⟩ := rfl
    change step instructions[32]! s = effect 32 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    change step instructions[33]! s = effect 33 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.bin .add .q (.reg .rdx) (.reg .rdi), 3⟩ := rfl
    change step instructions[34]! s = effect 34 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site35 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[35]! s = effect 35 s := by
    have op : instructions[35]! = ⟨.mov .b (.mem {base := some .rdx}) (.imm 34), 3⟩ := rfl
    change step instructions[35]! s = effect 35 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site36 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[36]! s = effect 36 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 56}), 4⟩ := rfl
    change step instructions[37]! s = effect 37 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩ := rfl
    change step instructions[38]! s = effect 38 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.jcc .b (21), 2⟩ := rfl
    change step instructions[39]! s = effect 39 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    change step instructions[40]! s = effect 40 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩ := rfl
    change step instructions[41]! s = effect 41 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rax), 2⟩ := rfl
    change step instructions[42]! s = effect 42 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[43]! s = effect 43 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.shift .shr .q (.reg .rcx) (.imm8 7), 4⟩ := rfl
    change step instructions[44]! s = effect 44 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump45 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-30)), 2⟩ s = s.setRipChecked (s.rip+2+(-30)) := by
  check_gs_send_prune_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp45 : instructions[45]! = ⟨.jmp (.rel (-30)), 2⟩ := by
  decide +kernel

private theorem jumpEffect45 (s : Cpu) :
    effect 45 s = jump30 s := by simp [effect]

theorem site45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  rw [jumpOp45,jumpEffect45]
  exact shortJump45 s running

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩ := rfl
    change step instructions[46]! s = effect 46 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[47]! s = effect 47 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.mov .b (.mem {base := some .rdx}) (.imm 10), 3⟩ := rfl
    change step instructions[48]! s = effect 48 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[49]! s = effect 49 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 48}), 4⟩ := rfl
    change step instructions[50]! s = effect 50 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ := rfl
    change step instructions[51]! s = effect 51 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 16}), 4⟩ := rfl
    change step instructions[52]! s = effect 52 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩ := rfl
    change step instructions[53]! s = effect 53 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.jcc .b (21), 2⟩ := rfl
    change step instructions[54]! s = effect 54 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site55 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[55]! s = effect 55 s := by
    have op : instructions[55]! = ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    change step instructions[55]! s = effect 55 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]
theorem site56 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩ := rfl
    change step instructions[56]! s = effect 56 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site57 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[57]! s = effect 57 s := by
    have op : instructions[57]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rax), 2⟩ := rfl
    change step instructions[57]! s = effect 57 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site58 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[58]! s = effect 58 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.shift .shr .q (.reg .rcx) (.imm8 7), 4⟩ := rfl
    change step instructions[59]! s = effect 59 s
    rw [op]
    check_gs_send_prune_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump60 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-30)), 2⟩ s = s.setRipChecked (s.rip+2+(-30)) := by
  check_gs_send_prune_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp60 : instructions[60]! = ⟨.jmp (.rel (-30)), 2⟩ := by
  decide +kernel

private theorem jumpEffect60 (s : Cpu) :
    effect 60 s = jump30 s := by simp [effect]

theorem site60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  rw [jumpOp60,jumpEffect60]
  exact shortJump60 s running

theorem site61 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩ := rfl
    change step instructions[61]! s = effect 61 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]


end Libp2p.GSSendPrune.X86_64
