import Proofs.GSSendIdsX86_64Effects
namespace Libp2p.GSSendIds.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 48}), 4⟩ := rfl
    change step instructions[23]! s = effect 23 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl
    change step instructions[24]! s = effect 24 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.jcc .e (94), 2⟩ := rfl
    change step instructions[25]! s = effect 25 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩ := rfl
    change step instructions[26]! s = effect 26 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[27]! s = effect 27 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 56}), 4⟩ := rfl
    change step instructions[28]! s = effect 28 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩ := rfl
    change step instructions[29]! s = effect 29 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.jcc .b (21), 2⟩ := rfl
    change step instructions[30]! s = effect 30 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ := rfl
    change step instructions[31]! s = effect 31 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.bin .or .q (.reg .rax) (.imm 128), 6⟩ := rfl
    change step instructions[32]! s = effect 32 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rax), 2⟩ := rfl
    change step instructions[33]! s = effect 33 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site34 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[34]! s = effect 34 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site35 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[35]! s = effect 35 s := by
    have op : instructions[35]! = ⟨.shift .shr .q (.reg .rcx) (.imm8 7), 4⟩ := rfl
    change step instructions[35]! s = effect 35 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump36 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-30)), 2⟩ s = s.setRipChecked (s.rip+2+(-30)) := by
  check_gs_send_ids_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp36 : instructions[36]! = ⟨.jmp (.rel (-30)), 2⟩ := by
  decide +kernel

private theorem jumpEffect36 (s : Cpu) :
    effect 36 s = jump30 s := by simp [effect]

theorem site36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  rw [jumpOp36,jumpEffect36]
  exact shortJump36 s running

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩ := rfl
    change step instructions[37]! s = effect 37 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site38 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[38]! s = effect 38 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 64}), 4⟩ := rfl
    change step instructions[39]! s = effect 39 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl
    change step instructions[40]! s = effect 40 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.jcc .e (33), 2⟩ := rfl
    change step instructions[41]! s = effect 41 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ := rfl
    change step instructions[42]! s = effect 42 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 56}), 4⟩ := rfl
    change step instructions[43]! s = effect 43 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    change step instructions[44]! s = effect 44 s
    rw [op]
    check_gs_send_ids_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GSSendIds.X86_64
