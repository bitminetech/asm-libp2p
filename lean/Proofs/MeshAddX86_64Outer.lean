import Proofs.MeshAddX86_64Effects
namespace Libp2p.MeshAdd.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site7 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[7]! s = effect 7 s := by
    have op : instructions[7]! = ⟨.imulr .q .r8 (.reg .r8) (some 64), 4⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site8 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[8]! s = effect 8 s := by
    have op : instructions[8]! = ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := 1360}), 7⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.imulr .q .r9 (.reg .rax) (some 184), 7⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 1328}), 7⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.imulr .q .r10 (.reg .rcx) (some 456), 7⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.bin .add .q (.reg .r10) (.mem {base := some .rdi, disp := 1344}), 7⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.MeshAdd.X86_64
