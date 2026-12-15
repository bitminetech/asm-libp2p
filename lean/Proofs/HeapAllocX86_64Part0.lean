import Proofs.HeapAllocX86_64Effects
namespace Libp2p.HeapAlloc.X86_64
open X86
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  have op : instructions[0]! = ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  have op : instructions[1]! = ⟨.mov .d (.reg .rcx) (.imm 6), 5⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  have op : instructions[2]! = ⟨.mov .d (.reg .r8) (.imm 64), 6⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  have op : instructions[3]! = ⟨.lea .q .r9 {base := some .rdi, disp := 1640}, 7⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  have op : instructions[4]! = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 1472}), 7⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  have op : instructions[5]! = ⟨.jcc .a 198, 6⟩ := rfl
  rw [op]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  have op : instructions[6]! = ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  have op : instructions[7]! = ⟨.bin .sub .q (.reg .rax) (.imm 16), 4⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  have op : instructions[8]! = ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  have op : instructions[9]! = ⟨.jcc .ae 12, 2⟩ := rfl
  rw [op]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  have op : instructions[10]! = ⟨.un .inc .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  have op : instructions[11]! = ⟨.bin .add .q (.reg .r8) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  have op : instructions[12]! = ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩ := rfl
  rw [op]
  check_heap_alloc_step

private theorem back13 (s : Cpu) (grow seek split : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel grow), 2⟩ s = effectWith grow seek split 13 s :=
  ShellAddress.X86_64.jump s grow 2 running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  have op : instructions[13]! = ⟨.jmp (.rel (-37)), 2⟩ := rfl
  rw [op]
  exact back13 s (-37) (-34) (-64) running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  have op : instructions[14]! = ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  have op : instructions[15]! = ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  have op : instructions[16]! = ⟨.bin .cmp .q (.reg .r10) (.imm (-1)), 4⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  have op : instructions[17]! = ⟨.jcc .ne 25, 2⟩ := rfl
  rw [op]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  have op : instructions[18]! = ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 1472}), 7⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  have op : instructions[19]! = ⟨.jcc .e 149, 6⟩ := rfl
  rw [op]
  exact ShellSize.X86_64.conditional_branch _ _ _ _ running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  have op : instructions[20]! = ⟨.un .inc .q (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step


end Libp2p.HeapAlloc.X86_64
