import Proofs.IdxDelX86_64Effects
namespace Libp2p.IdxDel.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
theorem site22 (s : Cpu) (running : s.ms = none) :
    step instructions[22]! s = effect 22 s := by
  have op : instructions[22]! = ⟨.mov .q (.reg .r11) (.reg .r9), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site23 (s : Cpu) (running : s.ms = none) :
    step instructions[23]! s = effect 23 s := by
  have op : instructions[23]! = ⟨.bin .sub .q (.reg .r11) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site24 (s : Cpu) (running : s.ms = none) :
    step instructions[24]! s = effect 24 s := by
  have op : instructions[24]! = ⟨.cmov .ae .q .r9 (.reg .r11), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site25 (s : Cpu) (running : s.ms = none) :
    step instructions[25]! s = effect 25 s := by
  have op : instructions[25]! = ⟨.un .dec .q (.reg .r10), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site26 (s : Cpu) (running : s.ms = none) :
    step instructions[26]! s = effect 26 s := by
  have op : instructions[26]! = ⟨.jcc .ne (-29#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site27 (s : Cpu) (running : s.ms = none) :
    step instructions[27]! s = effect 27 s := by
  have op : instructions[27]! = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site28 (s : Cpu) (running : s.ms = none) :
    step instructions[28]! s = effect 28 s := by
  have op : instructions[28]! = ⟨.jcc .ne (41#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site29 (s : Cpu) (running : s.ms = none) :
    step instructions[29]! s = effect 29 s := by
  have op : instructions[29]! = ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site30 (s : Cpu) (running : s.ms = none) :
    step instructions[30]! s = effect 30 s := by
  have op : instructions[30]! = ⟨.mov .d (.reg .r9) (.mem {base := some .rdi, index := some .rcx, scale := .s4}), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site31 (s : Cpu) (running : s.ms = none) :
    step instructions[31]! s = effect 31 s := by
  have op : instructions[31]! = ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site32 (s : Cpu) (running : s.ms = none) :
    step instructions[32]! s = effect 32 s := by
  have op : instructions[32]! = ⟨.jcc .e (68#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site33 (s : Cpu) (running : s.ms = none) :
    step instructions[33]! s = effect 33 s := by
  have op : instructions[33]! = ⟨.un .dec .q (.reg .r9), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site34 (s : Cpu) (running : s.ms = none) :
    step instructions[34]! s = effect 34 s := by
  have op : instructions[34]! = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site35 (s : Cpu) (running : s.ms = none) :
    step instructions[35]! s = effect 35 s := by
  have op : instructions[35]! = ⟨.jcc .ne (-122#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site36 (s : Cpu) (running : s.ms = none) :
    step instructions[36]! s = effect 36 s := by
  have op : instructions[36]! = ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rsi, disp := 0x8}), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site37 (s : Cpu) (running : s.ms = none) :
    step instructions[37]! s = effect 37 s := by
  have op : instructions[37]! = ⟨.jcc .ne (3#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site38 (s : Cpu) (running : s.ms = none) :
    step instructions[38]! s = effect 38 s := by
  have op : instructions[38]! = ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site39 (s : Cpu) (running : s.ms = none) :
    step instructions[39]! s = effect 39 s := by
  have op : instructions[39]! = ⟨.un .inc .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site40 (s : Cpu) (running : s.ms = none) :
    step instructions[40]! s = effect 40 s := by
  have op : instructions[40]! = ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site41 (s : Cpu) (running : s.ms = none) :
    step instructions[41]! s = effect 41 s := by
  have op : instructions[41]! = ⟨.jcc .b (-34#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site42 (s : Cpu) (running : s.ms = none) :
    step instructions[42]! s = effect 42 s := by
  have op : instructions[42]! = ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := rfl
  rw [op]
  check_delete_step

private theorem jump43 (s : Cpu) (j15 j43 j50 j58 : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel j43), 2⟩ s = effectWith j15 j43 j50 j58 43 s :=
  ShellAddress.X86_64.jump s j43 2 running

theorem site43 (s : Cpu) (running : s.ms = none) :
    step instructions[43]! s = effect 43 s := by
  have op : instructions[43]! = ⟨.jmp (.rel (-38#64)), 2⟩ := rfl
  rw [op]
  exact jump43 s (-34#64) (-38#64) (-29#64) (-51#64) running

end Libp2p.IdxDel.X86_64
