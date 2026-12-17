import Proofs.CandidatesX86_64Effect

namespace Libp2p.Candidates.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

@[local simp] private theorem num70 : (70 : Fin 86).val = 70 := rfl
@[local simp] private theorem num71 : (71 : Fin 86).val = 71 := rfl
@[local simp] private theorem num72 : (72 : Fin 86).val = 72 := rfl
@[local simp] private theorem num73 : (73 : Fin 86).val = 73 := rfl
@[local simp] private theorem num74 : (74 : Fin 86).val = 74 := rfl
@[local simp] private theorem num75 : (75 : Fin 86).val = 75 := rfl
@[local simp] private theorem num76 : (76 : Fin 86).val = 76 := rfl
@[local simp] private theorem num77 : (77 : Fin 86).val = 77 := rfl
@[local simp] private theorem num78 : (78 : Fin 86).val = 78 := rfl
@[local simp] private theorem num79 : (79 : Fin 86).val = 79 := rfl

theorem instructionEffect70 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[70]! s = effect 70 s := by
  change step ⟨.mov .q (.reg .rax) (.imm (-9223372036854775808)), 10⟩ s = _
  solveCandidatesStep running

theorem instructionEffect71 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[71]! s = effect 71 s := by
  change step ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect72 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[72]! s = effect 72 s := by
  change step ⟨.jmp (.rel (7)), 2⟩ s = _
  rw [VarintGet.X86_64.jump_relative _ _ _ running]; rfl

theorem instructionEffect73 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[73]! s = effect 73 s := by
  change step ⟨.mov .q (.reg .r11) (.imm 0), 7⟩ s = _
  solveCandidatesStep running

theorem instructionEffect74 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[74]! s = effect 74 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.reg .r11), 3⟩ s = _
  solveCandidatesStep running

theorem instructionEffect75 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[75]! s = effect 75 s := by
  change step ⟨.jcc .b (8), 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect76 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[76]! s = effect 76 s := by
  change step ⟨.mov .d (.mem {base := some .rcx, index := some .r9, scale := .s4}) (.reg .r8), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect77 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[77]! s = effect 77 s := by
  change step ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect78 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[78]! s = effect 78 s := by
  change step ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩ s = _
  solveCandidatesStep running

theorem instructionEffect79 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[79]! s = effect 79 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.imm 184), 7⟩ s = _
  solveCandidatesStep running


end Libp2p.Candidates.X86_64
