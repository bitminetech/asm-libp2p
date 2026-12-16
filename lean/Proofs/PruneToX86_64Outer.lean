import Proofs.PruneToX86_64Effects
namespace Libp2p.PruneTo.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.imulr .q .r8 (.reg .r8) (some 64), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := 1360}), 7⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.imulr .q .r9 (.reg .rax) (some 184), 7⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 1328}), 7⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.imulr .q .r10 (.reg .rcx) (some 456), 7⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.bin .add .q (.reg .r10) (.mem {base := some .rdi, disp := 1344}), 7⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.PruneTo.X86_64
