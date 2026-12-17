import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num30 : (30 : Fin 86).val = 30 := rfl
@[local simp] private theorem num31 : (31 : Fin 86).val = 31 := rfl
@[local simp] private theorem num32 : (32 : Fin 86).val = 32 := rfl
@[local simp] private theorem num33 : (33 : Fin 86).val = 33 := rfl
@[local simp] private theorem num34 : (34 : Fin 86).val = 34 := rfl
@[local simp] private theorem num35 : (35 : Fin 86).val = 35 := rfl
@[local simp] private theorem num36 : (36 : Fin 86).val = 36 := rfl
@[local simp] private theorem num37 : (37 : Fin 86).val = 37 := rfl
@[local simp] private theorem num38 : (38 : Fin 86).val = 38 := rfl
@[local simp] private theorem num39 : (39 : Fin 86).val = 39 := rfl

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.bin .test .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.jcc .ne (210), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.bin .test .q (.reg .r11) (.imm 256), 7⟩ s = _
  solveCandidatesStep running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.jcc .e (17), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 16}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 40}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.jcc .b (184), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 160}), 7⟩ s = _
  solveCandidatesStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveCandidatesStep running


end Libp2p.Candidates.X86_64
