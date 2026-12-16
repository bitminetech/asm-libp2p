import Proofs.PruneToX86_64Effects
namespace Libp2p.PruneTo.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site0 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[0]! s = effect 0 s := by
    have op : instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site1 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[1]! s = effect 1 s := by
    have op : instructions[1]! = ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site2 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[2]! s = effect 2 s := by
    have op : instructions[2]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site3 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[3]! s = effect 3 s := by
    have op : instructions[3]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site4 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[4]! s = effect 4 s := by
    have op : instructions[4]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site5 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[5]! s = effect 5 s := by
    have op : instructions[5]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 1352}), 7⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site6 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[6]! s = effect 6 s := by
    have op : instructions[6]! = ⟨.imulr .q .r8 (.reg .rax) none, 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.PruneTo.X86_64
