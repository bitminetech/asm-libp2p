import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num20 : (20 : Fin 86).val = 20 := rfl
@[local simp] private theorem num21 : (21 : Fin 86).val = 21 := rfl
@[local simp] private theorem num22 : (22 : Fin 86).val = 22 := rfl
@[local simp] private theorem num23 : (23 : Fin 86).val = 23 := rfl
@[local simp] private theorem num24 : (24 : Fin 86).val = 24 := rfl
@[local simp] private theorem num25 : (25 : Fin 86).val = 25 := rfl
@[local simp] private theorem num26 : (26 : Fin 86).val = 26 := rfl
@[local simp] private theorem num27 : (27 : Fin 86).val = 27 := rfl
@[local simp] private theorem num28 : (28 : Fin 86).val = 28 := rfl
@[local simp] private theorem num29 : (29 : Fin 86).val = 29 := rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 16}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.bin .or .q (.reg .r11) (.imm 1), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.bin .and .q (.reg .r11) (.imm 255), 7⟩ s = _
  solveCandidatesStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.bin .and .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.jcc .ne (232), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 24}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 255), 6⟩ s = _
  solveCandidatesStep running


end Libp2p.Candidates.X86_64
