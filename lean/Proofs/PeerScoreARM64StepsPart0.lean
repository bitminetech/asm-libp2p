import Proofs.PeerScoreARM64Scalar
namespace Libp2p.PeerScore.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt0 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 0)) (_grant : allowed s 0) :
    (program base).evalInst (instructions[0]'(by decide)) s = scalar base s 0 := by
  have op : instructions[0]'(by decide) = .stp .W64 .x29 .lr (.PreIndex .sp (-160)) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt1 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 1)) (_grant : allowed s 1) :
    (program base).evalInst (instructions[1]'(by decide)) s = scalar base s 1 := by
  have op : instructions[1]'(by decide) = .addSubImm .W64 .ADD .x29 .sp 0 false := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt2 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 2)) (_grant : allowed s 2) :
    (program base).evalInst (instructions[2]'(by decide)) s = scalar base s 2 := by
  have op : instructions[2]'(by decide) = .stp .W64 .x19 .x20 (.Offset .sp 16) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt3 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 3)) (_grant : allowed s 3) :
    (program base).evalInst (instructions[3]'(by decide)) s = scalar base s 3 := by
  have op : instructions[3]'(by decide) = .stp .W64 .x21 .x22 (.Offset .sp 32) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt4 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 4)) (_grant : allowed s 4) :
    (program base).evalInst (instructions[4]'(by decide)) s = scalar base s 4 := by
  have op : instructions[4]'(by decide) = .stp .W64 .x23 .x24 (.Offset .sp 48) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt5 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 5)) (_grant : allowed s 5) :
    (program base).evalInst (instructions[5]'(by decide)) s = scalar base s 5 := by
  have op : instructions[5]'(by decide) = .stp .W64 .x25 .x26 (.Offset .sp 64) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt6 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 6)) (_grant : allowed s 6) :
    (program base).evalInst (instructions[6]'(by decide)) s = scalar base s 6 := by
  have op : instructions[6]'(by decide) = .stp .W64 .x27 .x28 (.Offset .sp 80) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt7 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 7)) (_grant : allowed s 7) :
    (program base).evalInst (instructions[7]'(by decide)) s = scalar base s 7 := by
  have op : instructions[7]'(by decide) = .logicalShift .W64 .ORR .x27 .xzr .x0 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt8 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 8)) (_grant : allowed s 8) :
    (program base).evalInst (instructions[8]'(by decide)) s = scalar base s 8 := by
  have op : instructions[8]'(by decide) = .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt9 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 9)) (_grant : allowed s 9) :
    (program base).evalInst (instructions[9]'(by decide)) s = scalar base s 9 := by
  have op : instructions[9]'(by decide) = .ldr .W64 .X64 false .x23 (.Offset .x2 0) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt10 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 10)) (_grant : allowed s 10) :
    (program base).evalInst (instructions[10]'(by decide)) s = scalar base s 10 := by
  have op : instructions[10]'(by decide) = .logicalShift .W64 .ORR .x26 .xzr .x3 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt11 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 11)) (_grant : allowed s 11) :
    (program base).evalInst (instructions[11]'(by decide)) s = scalar base s 11 := by
  have op : instructions[11]'(by decide) = .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt12 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 12)) (_grant : allowed s 12) :
    (program base).evalInst (instructions[12]'(by decide)) s = scalar base s 12 := by
  have op : instructions[12]'(by decide) = .fmovGprVec true 1 0 7 31 16 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt13 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 13)) (_grant : allowed s 13) :
    (program base).evalInst (instructions[13]'(by decide)) s = scalar base s 13 := by
  have op : instructions[13]'(by decide) = .ldr .W64 .X64 false .x9 (.Offset .x27 920) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt14 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 14)) (_grant : allowed s 14) :
    (program base).evalInst (instructions[14]'(by decide)) s = scalar base s 14 := by
  have op : instructions[14]'(by decide) = .cbz .W64 false .x9 (464) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt15 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 15)) (_grant : allowed s 15) :
    (program base).evalInst (instructions[15]'(by decide)) s = scalar base s 15 := by
  have op : instructions[15]'(by decide) = .addSubShift .W64 .SUB .x0 .x0 .x27 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt16 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 16)) (_grant : allowed s 16) :
    (program base).evalInst (instructions[16]'(by decide)) s = scalar base s 16 := by
  have op : instructions[16]'(by decide) = .str .W64 .x0 (.Offset .sp 112) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt17 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 17)) (_grant : allowed s 17) :
    (program base).evalInst (instructions[17]'(by decide)) s = scalar base s 17 := by
  have op : instructions[17]'(by decide) = .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt18 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 18)) (_grant : allowed s 18) :
    (program base).evalInst (instructions[18]'(by decide)) s = scalar base s 18 := by
  have op : instructions[18]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 112 false := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt19 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 19)) (_grant : allowed s 19) :
    (program base).evalInst (instructions[19]'(by decide)) s = scalar base s 19 := by
  have op : instructions[19]'(by decide) = .addSubImm .W64 .ADD .x2 .sp 120 false := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt20 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 20)) (_grant : allowed s 20) :
    (program base).evalInst (instructions[20]'(by decide)) s = scalar base s 20 := by
  have op : instructions[20]'(by decide) = .bl (-27664) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt21 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 21)) (_grant : allowed s 21) :
    (program base).evalInst (instructions[21]'(by decide)) s = scalar base s 21 := by
  have op : instructions[21]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 120) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt22 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 22)) (_grant : allowed s 22) :
    (program base).evalInst (instructions[22]'(by decide)) s = scalar base s 22 := by
  have op : instructions[22]'(by decide) = .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt23 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 23)) (_grant : allowed s 23) :
    (program base).evalInst (instructions[23]'(by decide)) s = scalar base s 23 := by
  have op : instructions[23]'(by decide) = .moveWide .W64 .MOVZ .x21 0 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt24 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 24)) (_grant : allowed s 24) :
    (program base).evalInst (instructions[24]'(by decide)) s = scalar base s 24 := by
  have op : instructions[24]'(by decide) = .ldr .W64 .X64 false .x22 (.Offset .x27 1352) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt25 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 25)) (_grant : allowed s 25) :
    (program base).evalInst (instructions[25]'(by decide)) s = scalar base s 25 := by
  have op : instructions[25]'(by decide) = .addSubShift .W64 .SUBS .xzr .x21 .x22 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt26 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 26)) (_grant : allowed s 26) :
    (program base).evalInst (instructions[26]'(by decide)) s = scalar base s 26 := by
  have op : instructions[26]'(by decide) = .bCond .CS (284) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt27 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 27)) (_grant : allowed s 27) :
    (program base).evalInst (instructions[27]'(by decide)) s = scalar base s 27 := by
  have op : instructions[27]'(by decide) = .logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt28 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 28)) (_grant : allowed s 28) :
    (program base).evalInst (instructions[28]'(by decide)) s = scalar base s 28 := by
  have op : instructions[28]'(by decide) = .str .W64 .x0 (.Offset .sp 128) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt29 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 29)) (_grant : allowed s 29) :
    (program base).evalInst (instructions[29]'(by decide)) s = scalar base s 29 := by
  have op : instructions[29]'(by decide) = .logicalShift .W64 .ORR .x0 .xzr .x27 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt30 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 30)) (_grant : allowed s 30) :
    (program base).evalInst (instructions[30]'(by decide)) s = scalar base s 30 := by
  have op : instructions[30]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 128 false := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt31 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 31)) (_grant : allowed s 31) :
    (program base).evalInst (instructions[31]'(by decide)) s = scalar base s 31 := by
  have op : instructions[31]'(by decide) = .addSubImm .W64 .ADD .x2 .sp 136 false := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt32 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 32)) (_grant : allowed s 32) :
    (program base).evalInst (instructions[32]'(by decide)) s = scalar base s 32 := by
  have op : instructions[32]'(by decide) = .bl (-208) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt33 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 33)) (_grant : allowed s 33) :
    (program base).evalInst (instructions[33]'(by decide)) s = scalar base s 33 := by
  have op : instructions[33]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 136) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt34 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 34)) (_grant : allowed s 34) :
    (program base).evalInst (instructions[34]'(by decide)) s = scalar base s 34 := by
  have op : instructions[34]'(by decide) = .cbz .W64 false .x0 (244) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt35 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 35)) (_grant : allowed s 35) :
    (program base).evalInst (instructions[35]'(by decide)) s = scalar base s 35 := by
  have op : instructions[35]'(by decide) = .addSubShift .W64 .ADD .x0 .x27 .x0 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

theorem evalScalar0 (base : Word) (s : State) (i : Fin 139)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 0 ≤ i.val ∧ i.val < 36) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 139 at hi
  change 0 ≤ i ∧ i < 36 at range
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact evalAt11 base s pc grant
  · exact evalAt12 base s pc grant
  · exact evalAt13 base s pc grant
  · exact evalAt14 base s pc grant
  · exact evalAt15 base s pc grant
  · exact evalAt16 base s pc grant
  · exact evalAt17 base s pc grant
  · exact evalAt18 base s pc grant
  · exact evalAt19 base s pc grant
  · exact evalAt20 base s pc grant
  · exact evalAt21 base s pc grant
  · exact evalAt22 base s pc grant
  · exact evalAt23 base s pc grant
  · exact evalAt24 base s pc grant
  · exact evalAt25 base s pc grant
  · exact evalAt26 base s pc grant
  · exact evalAt27 base s pc grant
  · exact evalAt28 base s pc grant
  · exact evalAt29 base s pc grant
  · exact evalAt30 base s pc grant
  · exact evalAt31 base s pc grant
  · exact evalAt32 base s pc grant
  · exact evalAt33 base s pc grant
  · exact evalAt34 base s pc grant
  · exact evalAt35 base s pc grant

end Libp2p.PeerScore.ARM64
