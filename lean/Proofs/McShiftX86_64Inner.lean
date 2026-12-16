import Proofs.McShiftX86_64Effects
namespace Libp2p.McShift.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 48}), 4⟩ := rfl
    change step instructions[22]! s = effect 22 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.bin .add .q (.reg .r9) (.reg .r9), 3⟩ := rfl
    change step instructions[23]! s = effect 23 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ := rfl
    change step instructions[24]! s = effect 24 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r9), 5⟩ := rfl
    change step instructions[25]! s = effect 25 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩ := rfl
    change step instructions[26]! s = effect 26 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩ := rfl
    change step instructions[27]! s = effect 27 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ := rfl
    change step instructions[28]! s = effect 28 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ := rfl
    change step instructions[29]! s = effect 29 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-48525)) = true)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.call (.rel (-48525)), 5⟩ := rfl
    change step instructions[30]! s = effect 30 s
    rw [op]
    simp [BitVec.add_assoc] at reserve
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump31 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-138)), 5⟩ s = s.setRipChecked (s.rip+5+(-138)) := by
  check_mc_shift_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp31 : instructions[31]! = ⟨.jmp (.rel (-138)), 5⟩ := by
  decide +kernel

private theorem jumpEffect31 (s : Cpu) :
    effect 31 s = jump138 s := by simp [effect]

theorem site31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  rw [jumpOp31,jumpEffect31]
  exact shortJump31 s running

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    change step instructions[32]! s = effect 32 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := rfl
    change step instructions[33]! s = effect 33 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.ret, 1⟩ := rfl
    change step instructions[34]! s = effect 34 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.McShift.X86_64
