import Proofs.GSAnnounceX86_64Effects
namespace Libp2p.GSAnnounce.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site9 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[9]! s = effect 9 s := by
    have op : instructions[9]! = ⟨.bin .add .q (.reg .rdi) (.reg .rdx), 3⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site10 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[10]! s = effect 10 s := by
    have op : instructions[10]! = ⟨.bin .add .q (.reg .rdx) (.imm 184), 7⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site11 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[11]! s = effect 11 s := by
    have op : instructions[11]! = ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GSAnnounce.X86_64
