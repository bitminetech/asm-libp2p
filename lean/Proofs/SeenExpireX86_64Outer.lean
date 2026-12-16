import Proofs.SeenExpireX86_64Effects
namespace Libp2p.SeenExpire.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site12 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[12]! s = effect 12 s := by
    have op : instructions[12]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl
    change step instructions[12]! s = effect 12 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site13 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[13]! s = effect 13 s := by
    have op : instructions[13]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 32}), 4⟩ := rfl
    change step instructions[13]! s = effect 13 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩ := rfl
    change step instructions[14]! s = effect 14 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ := rfl
    change step instructions[15]! s = effect 15 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.shift .sar .q (.reg .rax) (.imm8 63), 4⟩ := rfl
    change step instructions[16]! s = effect 16 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.bin .and .q (.reg .rax) (.reg .r9), 3⟩ := rfl
    change step instructions[17]! s = effect 17 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩ := rfl
    change step instructions[18]! s = effect 18 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.imulr .q .rax (.reg .r8) (some 96), 4⟩ := rfl
    change step instructions[19]! s = effect 19 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩ := rfl
    change step instructions[20]! s = effect 20 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site21 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[21]! s = effect 21 s := by
    have op : instructions[21]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 40}), 4⟩ := rfl
    change step instructions[21]! s = effect 21 s
    rw [op]
    check_seen_expire_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.SeenExpire.X86_64
