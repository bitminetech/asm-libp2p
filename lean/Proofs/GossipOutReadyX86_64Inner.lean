import Proofs.GossipOutReadyX86_64Effects
namespace Libp2p.GossipOutReady.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rdi}), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site33 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[33]! s = effect 33 s := by
    have op : instructions[33]! = ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site34 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[34]! s = effect 34 s := by
    have op : instructions[34]! = ⟨.shift .shr .q (.reg .r11) (.imm8 2), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site35 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[35]! s = effect 35 s := by
    have op : instructions[35]! = ⟨.bin .and .q (.reg .r11) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site36 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[36]! s = effect 36 s := by
    have op : instructions[36]! = ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site37 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[37]! s = effect 37 s := by
    have op : instructions[37]! = ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site38 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[38]! s = effect 38 s := by
    have op : instructions[38]! = ⟨.shift .shr .q (.reg .r11) (.imm8 3), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GossipOutReady.X86_64
