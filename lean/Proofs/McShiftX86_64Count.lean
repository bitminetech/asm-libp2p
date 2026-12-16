import Proofs.McShiftX86_64Effects
namespace Libp2p.McShift.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ := rfl
    change step instructions[0]! s = effect 0 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl
    change step instructions[1]! s = effect 1 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    change step instructions[2]! s = effect 2 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1552}), 7⟩ := rfl
    change step instructions[3]! s = effect 3 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    change step instructions[4]! s = effect 4 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.jcc .e 122, 2⟩ := rfl
    change step instructions[5]! s = effect 5 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1544}), 7⟩ := rfl
    change step instructions[6]! s = effect 6 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 1400}), 7⟩ := rfl
    change step instructions[7]! s = effect 7 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩ := rfl
    change step instructions[8]! s = effect 8 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ := rfl
    change step instructions[9]! s = effect 9 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.shift .sar .q (.reg .rax) (.imm8 63), 4⟩ := rfl
    change step instructions[10]! s = effect 10 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.bin .and .q (.reg .rax) (.reg .r9), 3⟩ := rfl
    change step instructions[11]! s = effect 11 s
    rw [op]
    check_mc_shift_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.McShift.X86_64
