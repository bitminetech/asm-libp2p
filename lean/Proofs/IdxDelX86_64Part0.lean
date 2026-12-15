import Proofs.IdxDelX86_64Effects
namespace Libp2p.IdxDel.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
theorem site0 (s : Cpu) (running : s.ms = none) :
    step instructions[0]! s = effect 0 s := by
  have op : instructions[0]! = ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site1 (s : Cpu) (running : s.ms = none) :
    step instructions[1]! s = effect 1 s := by
  have op : instructions[1]! = ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 0x8}), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site2 (s : Cpu) (running : s.ms = none) :
    step instructions[2]! s = effect 2 s := by
  have op : instructions[2]! = ⟨.imulr .q .r9 (.mem {base := some .rsi, disp := 0x10}) none, 5⟩ := rfl
  rw [op]
  check_delete_step

theorem site3 (s : Cpu) (running : s.ms = none) :
    step instructions[3]! s = effect 3 s := by
  have op : instructions[3]! = ⟨.bin .add .q (.reg .r9) (.reg .rdx), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site4 (s : Cpu) (running : s.ms = none) :
    step instructions[4]! s = effect 4 s := by
  have op : instructions[4]! = ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site5 (s : Cpu) (running : s.ms = none) :
    step instructions[5]! s = effect 5 s := by
  have op : instructions[5]! = ⟨.bin .add .q (.reg .r9) (.imm 0x8), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site6 (s : Cpu) (running : s.ms = none) :
    step instructions[6]! s = effect 6 s := by
  have op : instructions[6]! = ⟨.mov .q (.reg .rax) (.imm 0xcbf29ce484222325), 10⟩ := rfl
  rw [op]
  check_delete_step

theorem site7 (s : Cpu) (running : s.ms = none) :
    step instructions[7]! s = effect 7 s := by
  have op : instructions[7]! = ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site8 (s : Cpu) (running : s.ms = none) :
    step instructions[8]! s = effect 8 s := by
  have op : instructions[8]! = ⟨.jcc .e (29#64), 2⟩ := rfl
  rw [op]
  check_delete_step

theorem site9 (s : Cpu) (running : s.ms = none) :
    step instructions[9]! s = effect 9 s := by
  have op : instructions[9]! = ⟨.movx .zero .d .b .r11 (.mem {base := some .r9}), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site10 (s : Cpu) (running : s.ms = none) :
    step instructions[10]! s = effect 10 s := by
  have op : instructions[10]! = ⟨.bin .xor .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site11 (s : Cpu) (running : s.ms = none) :
    step instructions[11]! s = effect 11 s := by
  have op : instructions[11]! = ⟨.mov .q (.reg .r11) (.imm 0x100000001b3), 10⟩ := rfl
  rw [op]
  check_delete_step

theorem site12 (s : Cpu) (running : s.ms = none) :
    step instructions[12]! s = effect 12 s := by
  have op : instructions[12]! = ⟨.imulr .q .rax (.reg .r11) none, 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site13 (s : Cpu) (running : s.ms = none) :
    step instructions[13]! s = effect 13 s := by
  have op : instructions[13]! = ⟨.un .inc .q (.reg .r9), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site14 (s : Cpu) (running : s.ms = none) :
    step instructions[14]! s = effect 14 s := by
  have op : instructions[14]! = ⟨.un .dec .q (.reg .r10), 3⟩ := rfl
  rw [op]
  check_delete_step

private theorem jump15 (s : Cpu) (j15 j43 j50 j58 : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel j15), 2⟩ s = effectWith j15 j43 j50 j58 15 s :=
  ShellAddress.X86_64.jump s j15 2 running

theorem site15 (s : Cpu) (running : s.ms = none) :
    step instructions[15]! s = effect 15 s := by
  have op : instructions[15]! = ⟨.jmp (.rel (-34#64)), 2⟩ := rfl
  rw [op]
  exact jump15 s (-34#64) (-38#64) (-29#64) (-51#64) running

theorem site16 (s : Cpu) (running : s.ms = none) :
    step instructions[16]! s = effect 16 s := by
  have op : instructions[16]! = ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site17 (s : Cpu) (running : s.ms = none) :
    step instructions[17]! s = effect 17 s := by
  have op : instructions[17]! = ⟨.mov .d (.reg .r10) (.imm 0x40), 6⟩ := rfl
  rw [op]
  check_delete_step

theorem site18 (s : Cpu) (running : s.ms = none) :
    step instructions[18]! s = effect 18 s := by
  have op : instructions[18]! = ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site19 (s : Cpu) (running : s.ms = none) :
    step instructions[19]! s = effect 19 s := by
  have op : instructions[19]! = ⟨.shift .shr .q (.reg .r11) (.imm8 63), 4⟩ := rfl
  rw [op]
  check_delete_step

theorem site20 (s : Cpu) (running : s.ms = none) :
    step instructions[20]! s = effect 20 s := by
  have op : instructions[20]! = ⟨.bin .add .q (.reg .rax) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_delete_step

theorem site21 (s : Cpu) (running : s.ms = none) :
    step instructions[21]! s = effect 21 s := by
  have op : instructions[21]! = ⟨.lea .q .r9 {base := some .r11, index := some .r9, scale := .s2}, 4⟩ := rfl
  rw [op]
  check_delete_step

end Libp2p.IdxDel.X86_64
