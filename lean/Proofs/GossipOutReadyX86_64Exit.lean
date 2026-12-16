import Proofs.GossipOutReadyX86_64Effects
namespace Libp2p.GossipOutReady.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site39 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[39]! s = effect 39 s := by
    have op : instructions[39]! = ⟨.bin .and .q (.reg .r11) (.reg .rcx), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site40 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[40]! s = effect 40 s := by
    have op : instructions[40]! = ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .r11), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site41 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[41]! s = effect 41 s := by
    have op : instructions[41]! = ⟨.bin .and .q (.reg .r9) (.reg .r10), 3⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site42 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[42]! s = effect 42 s := by
    have op : instructions[42]! = ⟨.jcc .e 14, 2⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site43 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[43]! s = effect 43 s := by
    have op : instructions[43]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site44 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[44]! s = effect 44 s := by
    have op : instructions[44]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site45 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-3900)) = true)
    : X86.step instructions[45]! s = effect 45 s := by
    have op : instructions[45]! = ⟨.call (.rel (-3900)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site46 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[46]! s = effect 46 s := by
    have op : instructions[46]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site47 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[47]! s = effect 47 s := by
    have op : instructions[47]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site48 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[48]! s = effect 48 s := by
    have op : instructions[48]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem backJump49 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-137)), 5⟩ s = s.setRipChecked (s.rip+5+(-137)) := by
  check_gossip_out_ready_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp49 : instructions[49]! = ⟨.jmp (.rel (-137)), 5⟩ := by
  decide +kernel

private theorem jumpEffect49 (s : Cpu) :
    effect 49 s = jump137 s := by simp [effect]

theorem site49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  rw [jumpOp49,jumpEffect49]
  exact backJump49 s running

theorem site50 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[50]! s = effect 50 s := by
    have op : instructions[50]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site51 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[51]! s = effect 51 s := by
    have op : instructions[51]! = ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site52 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[52]! s = effect 52 s := by
    have op : instructions[52]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_gossip_out_ready_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.GossipOutReady.X86_64
