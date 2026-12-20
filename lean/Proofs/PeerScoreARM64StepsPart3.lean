import Proofs.PeerScoreARM64Scalar
namespace Libp2p.PeerScore.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt108 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 108)) (_grant : allowed s 108) :
    (program base).evalInst (instructions[108]'(by decide)) s = scalar base s 108 := by
  have op : instructions[108]'(by decide) = .addSubImm .W64 .ADD .x2 .sp 104 false := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt109 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 109)) (_grant : allowed s 109) :
    (program base).evalInst (instructions[109]'(by decide)) s = scalar base s 109 := by
  have op : instructions[109]'(by decide) = .bl (124) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt110 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 110)) (_grant : allowed s 110) :
    (program base).evalInst (instructions[110]'(by decide)) s = scalar base s 110 := by
  have op : instructions[110]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 104) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt111 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 111)) (_grant : allowed s 111) :
    (program base).evalInst (instructions[111]'(by decide)) s = scalar base s 111 := by
  have op : instructions[111]'(by decide) = .ldrSimd .D64 16 (.Offset .sp 96) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt112 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 112)) (_grant : allowed s 112) :
    (program base).evalInst (instructions[112]'(by decide)) s = scalar base s 112 := by
  have op : instructions[112]'(by decide) = .ldr .W64 .X64 false .x9 (.Offset .x27 1008) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt113 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 113)) (_grant : allowed s 113) :
    (program base).evalInst (instructions[113]'(by decide)) s = scalar base s 113 := by
  have op : instructions[113]'(by decide) = .addSubShift .W64 .SUBS .xzr .x0 .x9 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt114 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 114)) (_grant : allowed s 114) :
    (program base).evalInst (instructions[114]'(by decide)) s = scalar base s 114 := by
  have op : instructions[114]'(by decide) = .bCond .LS (28) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt115 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 115)) (_grant : allowed s 115) :
    (program base).evalInst (instructions[115]'(by decide)) s = scalar base s 115 := by
  have op : instructions[115]'(by decide) = .addSubShift .W64 .SUB .x0 .x0 .x9 .LSL 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt116 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 116)) (_grant : allowed s 116) :
    (program base).evalInst (instructions[116]'(by decide)) s = scalar base s 116 := by
  have op : instructions[116]'(by decide) = .fmovGprVec true 1 0 3 0 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt117 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 117)) (_grant : allowed s 117) :
    (program base).evalInst (instructions[117]'(by decide)) s = scalar base s 117 := by
  have op : instructions[117]'(by decide) = .fpDataProc2 1 0 0 0 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt118 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 118)) (_grant : allowed s 118) :
    (program base).evalInst (instructions[118]'(by decide)) s = scalar base s 118 := by
  have op : instructions[118]'(by decide) = .ldrSimd .D64 1 (.Offset .x27 1000) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt119 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 119)) (_grant : allowed s 119) :
    (program base).evalInst (instructions[119]'(by decide)) s = scalar base s 119 := by
  have op : instructions[119]'(by decide) = .fpDataProc2 1 1 0 0 7 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt120 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 120)) (_grant : allowed s 120) :
    (program base).evalInst (instructions[120]'(by decide)) s = scalar base s 120 := by
  have op : instructions[120]'(by decide) = .fpDataProc2 1 7 2 16 16 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt121 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 121)) (_grant : allowed s 121) :
    (program base).evalInst (instructions[121]'(by decide)) s = scalar base s 121 := by
  have op : instructions[121]'(by decide) = .ldrSimd .D64 0 (.Offset .x19 128) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt122 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 122)) (_grant : allowed s 122) :
    (program base).evalInst (instructions[122]'(by decide)) s = scalar base s 122 := by
  have op : instructions[122]'(by decide) = .ldrSimd .D64 1 (.Offset .x27 1024) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt123 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 123)) (_grant : allowed s 123) :
    (program base).evalInst (instructions[123]'(by decide)) s = scalar base s 123 := by
  have op : instructions[123]'(by decide) = .fpCompare 1 1 0 0 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt124 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 124)) (_grant : allowed s 124) :
    (program base).evalInst (instructions[124]'(by decide)) s = scalar base s 124 := by
  have op : instructions[124]'(by decide) = .bCond .LE (24) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt125 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 125)) (_grant : allowed s 125) :
    (program base).evalInst (instructions[125]'(by decide)) s = scalar base s 125 := by
  have op : instructions[125]'(by decide) = .fpDataProc2 1 1 3 0 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt126 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 126)) (_grant : allowed s 126) :
    (program base).evalInst (instructions[126]'(by decide)) s = scalar base s 126 := by
  have op : instructions[126]'(by decide) = .fpDataProc2 1 0 0 0 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt127 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 127)) (_grant : allowed s 127) :
    (program base).evalInst (instructions[127]'(by decide)) s = scalar base s 127 := by
  have op : instructions[127]'(by decide) = .ldrSimd .D64 1 (.Offset .x27 1016) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt128 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 128)) (_grant : allowed s 128) :
    (program base).evalInst (instructions[128]'(by decide)) s = scalar base s 128 := by
  have op : instructions[128]'(by decide) = .fpDataProc2 1 1 0 0 7 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt129 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 129)) (_grant : allowed s 129) :
    (program base).evalInst (instructions[129]'(by decide)) s = scalar base s 129 := by
  have op : instructions[129]'(by decide) = .fpDataProc2 1 7 2 16 16 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt130 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 130)) (_grant : allowed s 130) :
    (program base).evalInst (instructions[130]'(by decide)) s = scalar base s 130 := by
  have op : instructions[130]'(by decide) = .strSimd .D64 16 (.Offset .x26 0) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt131 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 131)) (_grant : allowed s 131) :
    (program base).evalInst (instructions[131]'(by decide)) s = scalar base s 131 := by
  have op : instructions[131]'(by decide) = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt132 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 132)) (_grant : allowed s 132) :
    (program base).evalInst (instructions[132]'(by decide)) s = scalar base s 132 := by
  have op : instructions[132]'(by decide) = .ldp .W64 false .x27 .x28 (.Offset .sp 80) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt133 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 133)) (_grant : allowed s 133) :
    (program base).evalInst (instructions[133]'(by decide)) s = scalar base s 133 := by
  have op : instructions[133]'(by decide) = .ldp .W64 false .x25 .x26 (.Offset .sp 64) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt134 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 134)) (_grant : allowed s 134) :
    (program base).evalInst (instructions[134]'(by decide)) s = scalar base s 134 := by
  have op : instructions[134]'(by decide) = .ldp .W64 false .x23 .x24 (.Offset .sp 48) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt135 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 135)) (_grant : allowed s 135) :
    (program base).evalInst (instructions[135]'(by decide)) s = scalar base s 135 := by
  have op : instructions[135]'(by decide) = .ldp .W64 false .x21 .x22 (.Offset .sp 32) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt136 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 136)) (_grant : allowed s 136) :
    (program base).evalInst (instructions[136]'(by decide)) s = scalar base s 136 := by
  have op : instructions[136]'(by decide) = .ldp .W64 false .x19 .x20 (.Offset .sp 16) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt137 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 137)) (_grant : allowed s 137) :
    (program base).evalInst (instructions[137]'(by decide)) s = scalar base s 137 := by
  have op : instructions[137]'(by decide) = .ldp .W64 false .x29 .lr (.PostIndex .sp 160) := rfl
  rw [op]
  check_score_scalar _pc _grant s

private theorem evalAt138 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 138)) (_grant : allowed s 138) :
    (program base).evalInst (instructions[138]'(by decide)) s = scalar base s 138 := by
  have op : instructions[138]'(by decide) = .ret .lr := rfl
  rw [op]
  check_score_scalar _pc _grant s

theorem evalScalar3 (base : Word) (s : State) (i : Fin 139)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 108 ≤ i.val ∧ i.val < 139) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 139 at hi
  change 108 ≤ i ∧ i < 139 at range
  have idx : i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt108 base s pc grant
  · exact evalAt109 base s pc grant
  · exact evalAt110 base s pc grant
  · exact evalAt111 base s pc grant
  · exact evalAt112 base s pc grant
  · exact evalAt113 base s pc grant
  · exact evalAt114 base s pc grant
  · exact evalAt115 base s pc grant
  · exact evalAt116 base s pc grant
  · exact evalAt117 base s pc grant
  · exact evalAt118 base s pc grant
  · exact evalAt119 base s pc grant
  · exact evalAt120 base s pc grant
  · exact evalAt121 base s pc grant
  · exact evalAt122 base s pc grant
  · exact evalAt123 base s pc grant
  · exact evalAt124 base s pc grant
  · exact evalAt125 base s pc grant
  · exact evalAt126 base s pc grant
  · exact evalAt127 base s pc grant
  · exact evalAt128 base s pc grant
  · exact evalAt129 base s pc grant
  · exact evalAt130 base s pc grant
  · exact evalAt131 base s pc grant
  · exact evalAt132 base s pc grant
  · exact evalAt133 base s pc grant
  · exact evalAt134 base s pc grant
  · exact evalAt135 base s pc grant
  · exact evalAt136 base s pc grant
  · exact evalAt137 base s pc grant
  · exact evalAt138 base s pc grant

end Libp2p.PeerScore.ARM64
