import Proofs.GossipOutReadyX86_64Effects
namespace Libp2p.GossipOutReady.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 43941) = true)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.call (.rel (43941)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.jcc .e 128, 6⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.bin .add .q (.reg .rdi) (.reg .rdx), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.bin .add .q (.reg .rdx) (.imm 456), 7⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GossipOutReady.X86_64
