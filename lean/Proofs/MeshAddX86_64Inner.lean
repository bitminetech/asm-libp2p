import Proofs.MeshAddX86_64Effects
namespace Libp2p.MeshAdd.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r8}), 3⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.bin .or .q (.reg .rax) (.imm 2), 4⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .r11, disp := 288}), 7⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.MeshAdd.X86_64
