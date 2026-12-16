import Proofs.ScoreValidX86_64Effects
namespace Libp2p.ScoreValid.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ := rfl
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-12254)) = true)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.call (.rel (-12254)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩ := rfl
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump21 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-66)), 2⟩ s = s.setRipChecked (s.rip+2+(-66)) := by
  check_score_valid_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp21 : instructions[21]! = ⟨.jmp (.rel (-66)), 2⟩ := by
  decide +kernel

private theorem jumpEffect21 (s : Cpu) :
    effect 21 s = jump66 s := by simp [effect]

theorem site21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  rw [jumpOp21,jumpEffect21]
  exact shortJump21 s running

theorem site22 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[22]! s = effect 22 s := by
    have op : instructions[22]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := rfl
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_score_valid_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]


end Libp2p.ScoreValid.X86_64
