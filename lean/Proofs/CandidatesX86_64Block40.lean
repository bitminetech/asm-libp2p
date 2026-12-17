import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num40 : (40 : Fin 86).val = 40 := rfl
@[local simp] private theorem num41 : (41 : Fin 86).val = 41 := rfl
@[local simp] private theorem num42 : (42 : Fin 86).val = 42 := rfl
@[local simp] private theorem num43 : (43 : Fin 86).val = 43 := rfl
@[local simp] private theorem num44 : (44 : Fin 86).val = 44 := rfl
@[local simp] private theorem num45 : (45 : Fin 86).val = 45 := rfl
@[local simp] private theorem num46 : (46 : Fin 86).val = 46 := rfl
@[local simp] private theorem num47 : (47 : Fin 86).val = 47 := rfl
@[local simp] private theorem num48 : (48 : Fin 86).val = 48 := rfl
@[local simp] private theorem num49 : (49 : Fin 86).val = 49 := rfl

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.jcc .b (28), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-4503599627370496)), 10⟩ s = _
  solveCandidatesStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.jcc .b (43), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = _
  solveCandidatesStep running

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  change step ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  change step ⟨.jmp (.rel (37)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 9218868437227405312), 10⟩ s = _
  solveCandidatesStep running


end Libp2p.Candidates.X86_64
