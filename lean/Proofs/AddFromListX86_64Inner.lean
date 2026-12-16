import Proofs.AddFromListX86_64Effects
namespace Libp2p.AddFromList.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem site14 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[14]! s = effect 14 s := by
    have op : instructions[14]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site15 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[15]! s = effect 15 s := by
    have op : instructions[15]! = ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rcx), 5⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site16 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[16]! s = effect 16 s := by
    have op : instructions[16]! = ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site17 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[17]! s = effect 17 s := by
    have op : instructions[17]! = ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site18 (s : Cpu) (running : s.ms = none) (reserve : canonical (s.rip + 5 + (-30126)) = true)
    : X86.step instructions[18]! s = effect 18 s := by
    have op : instructions[18]! = ⟨.call (.rel (-30126)), 5⟩ := rfl
    simp [BitVec.add_assoc] at reserve
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site19 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[19]! s = effect 19 s := by
    have op : instructions[19]! = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

theorem site20 (s : Cpu) (running : s.ms = none)
    : X86.step instructions[20]! s = effect 20 s := by
    have op : instructions[20]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl
    rw [op]
    check_add_from_list_step <;> simp [Cpu.setRip,Cpu.setReg,running,BitVec.add_assoc]

end Libp2p.AddFromList.X86_64
