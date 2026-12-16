import Proofs.SeenExpireX86_64Effects
namespace Libp2p.SeenExpire.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 48}), 4⟩ := rfl
    change step instructions[22]! s = effect 22 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩ := rfl
    change step instructions[23]! s = effect 23 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 40}), 4⟩ := rfl
    change step instructions[24]! s = effect 24 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩ := rfl
    change step instructions[25]! s = effect 25 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site26 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[26]! s = effect 26 s := by
    have op : instructions[26]! = ⟨.jcc .a 11, 2⟩ := rfl
    change step instructions[26]! s = effect 26 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site27 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[27]! s = effect 27 s := by
    have op : instructions[27]! = ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r8), 4⟩ := rfl
    change step instructions[27]! s = effect 27 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site28 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + 48562) = true)
    : X86.step instructions[28]! s = effect 28 s := by
    have op : instructions[28]! = ⟨.call (.rel 48562), 5⟩ := rfl
    change step instructions[28]! s = effect 28 s
    rw [op]
    simp [BitVec.add_assoc] at reserve
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump29 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-89)), 2⟩ s = s.setRipChecked (s.rip+2+(-89)) := by
  check_seen_expire_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp29 : instructions[29]! = ⟨.jmp (.rel (-89)), 2⟩ := by
  decide +kernel

private theorem jumpEffect29 (s : Cpu) :
    effect 29 s = jump89 s := by simp [effect]

theorem site29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  rw [jumpOp29,jumpEffect29]
  exact shortJump29 s running

theorem site30 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[30]! s = effect 30 s := by
    have op : instructions[30]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    change step instructions[30]! s = effect 30 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site31 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[31]! s = effect 31 s := by
    have op : instructions[31]! = ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := rfl
    change step instructions[31]! s = effect 31 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site32 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[32]! s = effect 32 s := by
    have op : instructions[32]! = ⟨.ret, 1⟩ := rfl
    change step instructions[32]! s = effect 32 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.SeenExpire.X86_64
