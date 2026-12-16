import Proofs.GSAnnounceX86_64Effects
namespace Libp2p.GSAnnounce.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 32}), 4⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-8904)) = true)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.call (.rel (-8904)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.jcc .e 14, 2⟩ := rfl
    rw [op]
    check_gs_announce_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GSAnnounce.X86_64
