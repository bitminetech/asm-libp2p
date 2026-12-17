import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num60 : (60 : Fin 86).val = 60 := rfl
@[local simp] private theorem num61 : (61 : Fin 86).val = 61 := rfl
@[local simp] private theorem num62 : (62 : Fin 86).val = 62 := rfl
@[local simp] private theorem num63 : (63 : Fin 86).val = 63 := rfl
@[local simp] private theorem num64 : (64 : Fin 86).val = 64 := rfl
@[local simp] private theorem num65 : (65 : Fin 86).val = 65 := rfl
@[local simp] private theorem num66 : (66 : Fin 86).val = 66 := rfl
@[local simp] private theorem num67 : (67 : Fin 86).val = 67 := rfl
@[local simp] private theorem num68 : (68 : Fin 86).val = 68 := rfl
@[local simp] private theorem num69 : (69 : Fin 86).val = 69 := rfl

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-4503599627370496)), 10⟩ s = _
  solveCandidatesStep running

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[61]! s = effect 61 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect62 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[62]! s = effect 62 s := by
  change step ⟨.jcc .b (43), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect63 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[63]! s = effect 63 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = _
  solveCandidatesStep running

theorem instructionEffect64 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[64]! s = effect 64 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect65 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[65]! s = effect 65 s := by
  change step ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect66 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[66]! s = effect 66 s := by
  change step ⟨.jmp (.rel (37)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect67 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[67]! s = effect 67 s := by
  change step ⟨.mov .q (.reg .rax) (.imm 9218868437227405312), 10⟩ s = _
  solveCandidatesStep running

theorem instructionEffect68 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[68]! s = effect 68 s := by
  change step ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect69 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[69]! s = effect 69 s := by
  change step ⟨.jcc .b (15), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl


end Libp2p.Candidates.X86_64
