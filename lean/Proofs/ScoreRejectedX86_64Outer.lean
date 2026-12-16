import Proofs.ScoreRejectedX86_64Effects
namespace Libp2p.ScoreRejected.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.jcc .e 52, 2⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.movx .zero .d .w .rax (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.bin .add .q (.reg .rsi) (.imm 2), 4⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    rw [op]
    check_score_rejected_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]


end Libp2p.ScoreRejected.X86_64
