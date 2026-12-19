import Proofs.MuxErrorARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MuxError.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt0 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 0)) (_grant : allowed s 0) :
    (program base).evalInst (instructions[0]'(by decide)) s = scalar base s 0 := by
  have op : instructions[0]'(by decide) = .stp .W64 .x29 .lr (.PreIndex .sp (-32)) := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt1 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 1)) (_grant : allowed s 1) :
    (program base).evalInst (instructions[1]'(by decide)) s = scalar base s 1 := by
  have op : instructions[1]'(by decide) = .addSubImm .W64 .ADD .x29 .sp 0 false := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt2 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 2)) (_grant : allowed s 2) :
    (program base).evalInst (instructions[2]'(by decide)) s = scalar base s 2 := by
  have op : instructions[2]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .x1 0) := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt3 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 3)) (_grant : allowed s 3) :
    (program base).evalInst (instructions[3]'(by decide)) s = scalar base s 3 := by
  have op : instructions[3]'(by decide) = .moveWide .W64 .MOVZ .x5 7 0 := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt4 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 4)) (_grant : allowed s 4) :
    (program base).evalInst (instructions[4]'(by decide)) s = scalar base s 4 := by
  have op : instructions[4]'(by decide) = .str .W64 .x5 (.Offset .sp 16) := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt5 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 5)) (_grant : allowed s 5) :
    (program base).evalInst (instructions[5]'(by decide)) s = scalar base s 5 := by
  have op : instructions[5]'(by decide) = .str .W64 .x4 (.Offset .sp 24) := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt6 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 6)) (_grant : allowed s 6) :
    (program base).evalInst (instructions[6]'(by decide)) s = scalar base s 6 := by
  have op : instructions[6]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 16 false := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt7 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 7)) (_grant : allowed s 7) :
    (program base).evalInst (instructions[7]'(by decide)) s = scalar base s 7 := by
  have op : instructions[7]'(by decide) = .bl (-13500) := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt8 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 8)) (_grant : allowed s 8) :
    (program base).evalInst (instructions[8]'(by decide)) s = scalar base s 8 := by
  have op : instructions[8]'(by decide) = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt9 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 9)) (_grant : allowed s 9) :
    (program base).evalInst (instructions[9]'(by decide)) s = scalar base s 9 := by
  have op : instructions[9]'(by decide) = .ldp .W64 false .x29 .lr (.PostIndex .sp 32) := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

private theorem evalAt10 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 10)) (_grant : allowed s 10) :
    (program base).evalInst (instructions[10]'(by decide)) s = scalar base s 10 := by
  have op : instructions[10]'(by decide) = .ret .lr := rfl
  rw [op]
  check_mux_error_scalar _pc _grant s

theorem evalScalar0 (base : Word) (s : State) (i : Fin 11)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 0 ≤ i.val ∧ i.val < 11) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 11 at hi
  change 0 ≤ i ∧ i < 11 at range
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt0 base s pc grant
  · exact evalAt1 base s pc grant
  · exact evalAt2 base s pc grant
  · exact evalAt3 base s pc grant
  · exact evalAt4 base s pc grant
  · exact evalAt5 base s pc grant
  · exact evalAt6 base s pc grant
  · exact evalAt7 base s pc grant
  · exact evalAt8 base s pc grant
  · exact evalAt9 base s pc grant
  · exact evalAt10 base s pc grant

end Libp2p.MuxError.ARM64
