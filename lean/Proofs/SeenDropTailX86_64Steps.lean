import Proofs.SeenDropTailX86_64Effects
namespace Libp2p.SeenDropTail.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
theorem instructionEffect (i : Fin 6) (s : Cpu) (running : s.ms = none)
    (returning : i.val  = 3 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl
  · have op : instructions[0]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩ := rfl
    change step instructions[0]! s = effect 0 s
    rw [op]
    check_drop_step <;> simp [Cpu.setRip,Cpu.setReg,running]
  · have op : instructions[1]! = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl
    change step instructions[1]! s = effect 1 s
    rw [op]
    check_drop_step <;> simp [Cpu.setRip,Cpu.setReg,running]
  · have op : instructions[2]! = ⟨.jcc .ne (1#64), 2⟩ := rfl
    change step instructions[2]! s = effect 2 s
    rw [op]
    check_drop_step <;> simp [Cpu.setRip,Cpu.setReg,running]
  · have op : instructions[3]! = ⟨.ret, 1⟩ := rfl
    change step instructions[3]! s = effect 3 s
    rw [op]
    have passed := returning rfl
    check_drop_step <;> simp [Cpu.setRip,Cpu.setReg,running]
  · have op : instructions[4]! = ⟨.un .dec .q (.reg .rax), 3⟩ := rfl
    change step instructions[4]! s = effect 4 s
    rw [op]
    check_drop_step <;> simp [Cpu.setRip,Cpu.setReg,running]
  · have op : instructions[5]! = ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ := rfl
    change step instructions[5]! s = effect 5 s
    rw [op]
    check_drop_step <;> simp [Cpu.setRip,Cpu.setReg,running]

end Libp2p.SeenDropTail.X86_64
