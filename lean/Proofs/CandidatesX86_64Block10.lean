import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num10 : (10 : Fin 86).val = 10 := rfl
@[local simp] private theorem num11 : (11 : Fin 86).val = 11 := rfl
@[local simp] private theorem num12 : (12 : Fin 86).val = 12 := rfl
@[local simp] private theorem num13 : (13 : Fin 86).val = 13 := rfl
@[local simp] private theorem num14 : (14 : Fin 86).val = 14 := rfl
@[local simp] private theorem num15 : (15 : Fin 86).val = 15 := rfl
@[local simp] private theorem num16 : (16 : Fin 86).val = 16 := rfl
@[local simp] private theorem num17 : (17 : Fin 86).val = 17 := rfl
@[local simp] private theorem num18 : (18 : Fin 86).val = 18 := rfl
@[local simp] private theorem num19 : (19 : Fin 86).val = 19 := rfl

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.jcc .e (305), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 80}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.jcc .e (291), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 16}), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.bin .test .q (.reg .r11) (.imm 512), 7⟩ s = _
  solveCandidatesStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.jcc .e (13), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.bin .test .q (.reg .r10) (.imm 1), 7⟩ s = _
  solveCandidatesStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.jcc .e (265), 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩ s = _
  solveCandidatesStep running


end Libp2p.Candidates.X86_64
