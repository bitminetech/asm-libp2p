import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num50 : (50 : Fin 86).val = 50 := rfl
@[local simp] private theorem num51 : (51 : Fin 86).val = 51 := rfl
@[local simp] private theorem num52 : (52 : Fin 86).val = 52 := rfl
@[local simp] private theorem num53 : (53 : Fin 86).val = 53 := rfl
@[local simp] private theorem num54 : (54 : Fin 86).val = 54 := rfl
@[local simp] private theorem num55 : (55 : Fin 86).val = 55 := rfl
@[local simp] private theorem num56 : (56 : Fin 86).val = 56 := rfl
@[local simp] private theorem num57 : (57 : Fin 86).val = 57 := rfl
@[local simp] private theorem num58 : (58 : Fin 86).val = 58 := rfl
@[local simp] private theorem num59 : (59 : Fin 86).val = 59 := rfl

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  change step ⟨.jcc .b (15), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveCandidatesStep running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  change step ⟨.bin .add .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  change step ⟨.jmp (.rel (7)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  change step ⟨.mov .q (.reg .r10) (.imm (-1)), 7⟩ s = _
  solveCandidatesStep running

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 32}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveCandidatesStep running

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[58]! s = effect 58 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  change step ⟨.jcc .b (28), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl


end Libp2p.Candidates.X86_64
