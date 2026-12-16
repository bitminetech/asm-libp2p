import Proofs.GSSendPartialX86_64Effects
namespace Libp2p.GSSendPartial.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site45 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 64}), 4⟩ := rfl
    change step instructions[45]! s = effect 45 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩ := rfl
    change step instructions[46]! s = effect 46 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 56}), 4⟩ := rfl
    change step instructions[47]! s = effect 47 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    change step instructions[48]! s = effect 48 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site49 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[49]! s = effect 49 s := by
    have op : instructions[49]! = ⟨.jcc .e (21), 2⟩ := rfl
    change step instructions[49]! s = effect 49 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.movx .zero .d .b .r8 (.mem {base := some .rcx}), 4⟩ := rfl
    change step instructions[50]! s = effect 50 s
    rw [op]
    have trunc : ∀ x : BitVec 8, Value.trunc .b (x.setWidth 64) = x.setWidth 64 := by decide +kernel
    simp [step,Cpu.stopped,running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,
      Ea.addr,Ea.offset,Regs.get,Scale.toVal,Value.zext,Mem.readSize,Mem.readN,Size.bytes,trunc,effect,regular]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .r8), 3⟩ := rfl
    change step instructions[51]! s = effect 51 s
    rw [op]
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, VarintPut.X86_64.write_byte, effect,regular]

theorem site52 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    change step instructions[52]! s = effect 52 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site53 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[53]! s = effect 53 s := by
    have op : instructions[53]! = ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    change step instructions[53]! s = effect 53 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site54 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[54]! s = effect 54 s := by
    have op : instructions[54]! = ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩ := rfl
    change step instructions[54]! s = effect 54 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump55 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-26)), 2⟩ s = s.setRipChecked (s.rip+2+(-26)) := by
  check_gs_send_partial_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp55 : instructions[55]! = ⟨.jmp (.rel (-26)), 2⟩ := by
  decide +kernel

private theorem jumpEffect55 (s : Cpu) :
    effect 55 s = jump26 s := by simp [effect]

theorem site55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  rw [jumpOp55,jumpEffect55]
  exact shortJump55 s running

theorem site56 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[56]! s = effect 56 s := by
    have op : instructions[56]! = ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩ := rfl
    change step instructions[56]! s = effect 56 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump57 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-98)), 2⟩ s = s.setRipChecked (s.rip+2+(-98)) := by
  check_gs_send_partial_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp57 : instructions[57]! = ⟨.jmp (.rel (-98)), 2⟩ := by
  decide +kernel

private theorem jumpEffect57 (s : Cpu) :
    effect 57 s = jump98 s := by simp [effect]

theorem site57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  rw [jumpOp57,jumpEffect57]
  exact shortJump57 s running

theorem site58 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[58]! s = effect 58 s := by
    have op : instructions[58]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    change step instructions[58]! s = effect 58 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site59 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[59]! s = effect 59 s := by
    have op : instructions[59]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    change step instructions[59]! s = effect 59 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site60 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[60]! s = effect 60 s := by
    have op : instructions[60]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
    change step instructions[60]! s = effect 60 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site61 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[61]! s = effect 61 s := by
    have op : instructions[61]! = ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rcx), 4⟩ := rfl
    change step instructions[61]! s = effect 61 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site62 (s : Cpu) (running : s.ms = none) (release : canonical (s.rip + 5 - 48427) = true)
    : X86.step instructions[62]! s = effect 62 s := by
    have op : instructions[62]! = ⟨.call (.rel (-48427)), 5⟩ := rfl
    change step instructions[62]! s = effect 62 s
    rw [op]
    have passed := release
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc] at passed
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site63 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[63]! s = effect 63 s := by
    have op : instructions[63]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    change step instructions[63]! s = effect 63 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site64 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[64]! s = effect 64 s := by
    have op : instructions[64]! = ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ := rfl
    change step instructions[64]! s = effect 64 s
    rw [op]
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site65 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[65]! s = effect 65 s := by
    have op : instructions[65]! = ⟨.ret, 1⟩ := rfl
    change step instructions[65]! s = effect 65 s
    rw [op]
    have passed := returning
    check_gs_send_partial_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GSSendPartial.X86_64
