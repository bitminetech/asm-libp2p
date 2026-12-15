import Proofs.IdxDelX86_64Effects
namespace Libp2p.IdxDel.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
theorem site44 (s : Cpu) (running : s.ms = none) :
    step instructions[44]! s = effect 44 s := by
  have op : instructions[44]! = ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site45 (s : Cpu) (running : s.ms = none) :
    step instructions[45]! s = effect 45 s := by
  have op : instructions[45]! = ⟨.jcc .a (12#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site46 (s : Cpu) (running : s.ms = none) :
    step instructions[46]! s = effect 46 s := by
  have op : instructions[46]! = ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site47 (s : Cpu) (running : s.ms = none) :
    step instructions[47]! s = effect 47 s := by
  have op : instructions[47]! = ⟨.jcc .be (17#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site48 (s : Cpu) (running : s.ms = none) :
    step instructions[48]! s = effect 48 s := by
  have op : instructions[48]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site49 (s : Cpu) (running : s.ms = none) :
    step instructions[49]! s = effect 49 s := by
  have op : instructions[49]! = ⟨.jcc .a (12#64), 2⟩ := rfl
  rw [op]
  check_delete_step

private theorem jump50 (s : Cpu) (j15 j43 j50 j58 : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel j50), 2⟩ s = effectWith j15 j43 j50 j58 50 s :=
  ShellAddress.X86_64.jump s j50 2 running

theorem site50 (s : Cpu) (running : s.ms = none) :
    step instructions[50]! s = effect 50 s := by
  have op : instructions[50]! = ⟨.jmp (.rel (-29#64)), 2⟩ := rfl
  rw [op]
  exact jump50 s (-34#64) (-38#64) (-29#64) (-51#64) running

theorem site51 (s : Cpu) (running : s.ms = none) :
    step instructions[51]! s = effect 51 s := by
  have op : instructions[51]! = ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site52 (s : Cpu) (running : s.ms = none) :
    step instructions[52]! s = effect 52 s := by
  have op : instructions[52]! = ⟨.jcc .a (-34#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site53 (s : Cpu) (running : s.ms = none) :
    step instructions[53]! s = effect 53 s := by
  have op : instructions[53]! = ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site54 (s : Cpu) (running : s.ms = none) :
    step instructions[54]! s = effect 54 s := by
  have op : instructions[54]! = ⟨.jcc .be (-39#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site55 (s : Cpu) (running : s.ms = none) :
    step instructions[55]! s = effect 55 s := by
  have op : instructions[55]! = ⟨.mov .d (.reg .rax) (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site56 (s : Cpu) (running : s.ms = none) :
    step instructions[56]! s = effect 56 s := by
  have op : instructions[56]! = ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.reg .rax), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site57 (s : Cpu) (running : s.ms = none) :
    step instructions[57]! s = effect 57 s := by
  have op : instructions[57]! = ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_delete_step

private theorem jump58 (s : Cpu) (j15 j43 j50 j58 : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel j58), 2⟩ s = effectWith j15 j43 j50 j58 58 s :=
  ShellAddress.X86_64.jump s j58 2 running

theorem site58 (s : Cpu) (running : s.ms = none) :
    step instructions[58]! s = effect 58 s := by
  have op : instructions[58]! = ⟨.jmp (.rel (-51#64)), 2⟩ := rfl
  rw [op]
  exact jump58 s (-34#64) (-38#64) (-29#64) (-51#64) running

theorem site59 (s : Cpu) (running : s.ms = none) :
    step instructions[59]! s = effect 59 s := by
  have op : instructions[59]! = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site60 (s : Cpu) (running : s.ms = none) :
    step instructions[60]! s = effect 60 s := by
  have op : instructions[60]! = ⟨.jcc .e (8#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site61 (s : Cpu) (running : s.ms = none) :
    step instructions[61]! s = effect 61 s := by
  have op : instructions[61]! = ⟨.mov .d (.mem {base := some .rdi, index := some .r8, scale := .s4}) (.imm 0x0), 8⟩ := rfl
  rw [op]
  check_delete_step

theorem site62 (s : Cpu) (running : s.ms = none) :
    step instructions[62]! s = effect 62 s := by
  have op : instructions[62]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site63 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[63]! s = effect 63 s := by
  have op : instructions[63]! = ⟨.ret, 1⟩ := rfl
  rw [op]
  check_delete_step <;> simp [Cpu.setRip,Cpu.setReg,running]

end Libp2p.IdxDel.X86_64
