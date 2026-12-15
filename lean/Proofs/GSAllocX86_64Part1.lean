import Proofs.GSAllocX86_64Effects
namespace Libp2p.GSAlloc.X86_64
open X86
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  have op : instructions[23]! = ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩ := rfl
  rw [op]
  check_gs_alloc_step

private theorem back24 (s : Cpu) (grow seek split : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel seek), 2⟩ s = effectWith grow seek split 24 s :=
  ShellAddress.X86_64.jump s seek 2 running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  have op : instructions[24]! = ⟨.jmp (.rel (-34)), 2⟩ := rfl
  rw [op]
  exact back24 s (-37) (-34) (-64) running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  have op : instructions[25]! = ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 1464}), 7⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  have op : instructions[26]! = ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  have op : instructions[27]! = ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  have op : instructions[28]! = ⟨.bin .add .q (.reg .rax) (.imm 16), 4⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  have op : instructions[29]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  have op : instructions[30]! = ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  have op : instructions[31]! = ⟨.mov .q (.reg .rax) (.mem {base := some .r11, disp := 8}), 4⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  have op : instructions[32]! = ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  have op : instructions[33]! = ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  have op : instructions[34]! = ⟨.jcc .e 14, 2⟩ := rfl
  rw [op]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  have op : instructions[35]! = ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  have op : instructions[36]! = ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  have op : instructions[37]! = ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 8⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  have op : instructions[38]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}), 4⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  have op : instructions[39]! = ⟨.mov .q (.mem {base := some .r11, disp := 16}) (.imm (-1)), 8⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  have op : instructions[40]! = ⟨.mov .q (.mem {base := some .r11, disp := 24}) (.reg .rax), 4⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  have op : instructions[41]! = ⟨.mov .q (.mem {base := some .r11, disp := 32}) (.imm 0), 8⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  have op : instructions[42]! = ⟨.bin .cmp .q (.reg .r8) (.reg .rsi), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  have op : instructions[43]! = ⟨.jcc .e 59, 2⟩ := rfl
  rw [op]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  have op : instructions[44]! = ⟨.un .dec .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  have op : instructions[45]! = ⟨.shift .shr .q (.reg .r8) (.imm8 1), 3⟩ := rfl
  rw [op]
  check_gs_alloc_step


end Libp2p.GSAlloc.X86_64
