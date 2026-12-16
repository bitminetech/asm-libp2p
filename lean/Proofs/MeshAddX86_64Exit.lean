import Proofs.MeshAddX86_64Effects
namespace Libp2p.MeshAdd.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.mem {base := some .r8, disp := 8}) (.reg .rdx), 4⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.mov .q (.mem {base := some .r11, disp := 288}) (.reg .rcx), 7⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .r9), 4⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.reg .r10), 4⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-11226)) = true)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.call (.rel (-11226)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_mesh_add_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.MeshAdd.X86_64
