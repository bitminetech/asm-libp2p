import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num0 : (0 : Fin 86).val = 0 := rfl
@[local simp] private theorem num1 : (1 : Fin 86).val = 1 := rfl
@[local simp] private theorem num2 : (2 : Fin 86).val = 2 := rfl
@[local simp] private theorem num3 : (3 : Fin 86).val = 3 := rfl
@[local simp] private theorem num4 : (4 : Fin 86).val = 4 := rfl
@[local simp] private theorem num5 : (5 : Fin 86).val = 5 := rfl
@[local simp] private theorem num6 : (6 : Fin 86).val = 6 := rfl
@[local simp] private theorem num7 : (7 : Fin 86).val = 7 := rfl
@[local simp] private theorem num8 : (8 : Fin 86).val = 8 := rfl
@[local simp] private theorem num9 : (9 : Fin 86).val = 9 := rfl

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .d (.reg .r8) (.imm 0), 6⟩ s = _
  solveCandidatesStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .d (.reg .r9) (.imm 0), 6⟩ s = _
  solveCandidatesStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.jcc .ae (359), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .d (.reg .r10) (.mem {base := some .rdi, disp := 4}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.imm 1), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.jcc .ne (322), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := 72}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.bin .test .q (.reg .r10) (.imm 2), 7⟩ s = _
  solveCandidatesStep running


end Libp2p.Candidates.X86_64
