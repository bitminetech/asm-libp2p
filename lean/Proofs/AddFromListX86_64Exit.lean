import Proofs.AddFromListX86_64Effects
namespace Libp2p.AddFromList.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

private theorem shortJump22 (s : Cpu) (running : s.ms = none) :
    X86.step ⟨.jmp (.rel (-78)), 2⟩ s = s.setRipChecked (s.rip+2+(-78)) := by
  check_add_from_list_step <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

private theorem jumpOp22 : instructions[22]! = ⟨.jmp (.rel (-78)), 2⟩ := by
  decide +kernel

private theorem jumpEffect22 (s : Cpu) :
    effect 22 s = jump78 s := by simp [effect]

theorem site22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  rw [jumpOp22,jumpEffect22]
  exact shortJump22 s running

theorem site23 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[23]! s = effect 23 s := by
    have op : instructions[23]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site24 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[24]! s = effect 24 s := by
    have op : instructions[24]! = ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site25 (s : Cpu) (running : s.ms = none) (returning : canonical (s.mem.readSize .q s.regs.rsp) = true)
    : X86.step instructions[25]! s = effect 25 s := by
    have op : instructions[25]! = ⟨.ret, 1⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.AddFromList.X86_64
