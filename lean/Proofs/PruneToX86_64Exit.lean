import Proofs.PruneToX86_64Effects
namespace Libp2p.PruneTo.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-191)) = true)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.call (.rel (-191)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site29 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-7725)) = true)
    : X86.step instructions[29]! s = effect 29 s := by
    have op : instructions[29]! = ⟨.call (.rel (-7725)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_prune_to_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.PruneTo.X86_64
