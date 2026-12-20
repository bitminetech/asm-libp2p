import Proofs.YamuxFrameARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt72 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 72)) (_grant : allowed s 72) :
    (program base).evalInst (instructions[72]'(by decide)) s = scalar base s 72 := by
  have op : instructions[72]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .sp 48) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt73 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 73)) (_grant : allowed s 73) :
    (program base).evalInst (instructions[73]'(by decide)) s = scalar base s 73 := by
  have op : instructions[73]'(by decide) = .str .W64 .x6 (.Offset .sp 64) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt74 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 74)) (_grant : allowed s 74) :
    (program base).evalInst (instructions[74]'(by decide)) s = scalar base s 74 := by
  have op : instructions[74]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .sp 112) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt75 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 75)) (_grant : allowed s 75) :
    (program base).evalInst (instructions[75]'(by decide)) s = scalar base s 75 := by
  have op : instructions[75]'(by decide) = .logicalImm .W64 .AND .x5 .x5 1 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt76 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 76)) (_grant : allowed s 76) :
    (program base).evalInst (instructions[76]'(by decide)) s = scalar base s 76 := by
  have op : instructions[76]'(by decide) = .moveWide .W64 .MOVZ .x6 1 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt77 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 77)) (_grant : allowed s 77) :
    (program base).evalInst (instructions[77]'(by decide)) s = scalar base s 77 := by
  have op : instructions[77]'(by decide) = .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt78 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 78)) (_grant : allowed s 78) :
    (program base).evalInst (instructions[78]'(by decide)) s = scalar base s 78 := by
  have op : instructions[78]'(by decide) = .str .W64 .x6 (.Offset .sp 80) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt79 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 79)) (_grant : allowed s 79) :
    (program base).evalInst (instructions[79]'(by decide)) s = scalar base s 79 := by
  have op : instructions[79]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 64 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt80 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 80)) (_grant : allowed s 80) :
    (program base).evalInst (instructions[80]'(by decide)) s = scalar base s 80 := by
  have op : instructions[80]'(by decide) = .addSubImm .W64 .ADD .x2 .sp 88 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt81 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 81)) (_grant : allowed s 81) :
    (program base).evalInst (instructions[81]'(by decide)) s = scalar base s 81 := by
  have op : instructions[81]'(by decide) = .bl (-77508) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt82 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 82)) (_grant : allowed s 82) :
    (program base).evalInst (instructions[82]'(by decide)) s = scalar base s 82 := by
  have op : instructions[82]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .sp 88) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt83 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 83)) (_grant : allowed s 83) :
    (program base).evalInst (instructions[83]'(by decide)) s = scalar base s 83 := by
  have op : instructions[83]'(by decide) = .addSubImm .W64 .ADDS .xzr .x5 1 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt84 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 84)) (_grant : allowed s 84) :
    (program base).evalInst (instructions[84]'(by decide)) s = scalar base s 84 := by
  have op : instructions[84]'(by decide) = .bCond .EQ (684) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt85 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 85)) (_grant : allowed s 85) :
    (program base).evalInst (instructions[85]'(by decide)) s = scalar base s 85 := by
  have op : instructions[85]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt86 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 86)) (_grant : allowed s 86) :
    (program base).evalInst (instructions[86]'(by decide)) s = scalar base s 86 := by
  have op : instructions[86]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .sp 48) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt87 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 87)) (_grant : allowed s 87) :
    (program base).evalInst (instructions[87]'(by decide)) s = scalar base s 87 := by
  have op : instructions[87]'(by decide) = .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt88 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 88)) (_grant : allowed s 88) :
    (program base).evalInst (instructions[88]'(by decide)) s = scalar base s 88 := by
  have op : instructions[88]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .sp 112) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt89 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 89)) (_grant : allowed s 89) :
    (program base).evalInst (instructions[89]'(by decide)) s = scalar base s 89 := by
  have op : instructions[89]'(by decide) = .str .W64 .x6 (.Offset .x4 1480) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt90 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 90)) (_grant : allowed s 90) :
    (program base).evalInst (instructions[90]'(by decide)) s = scalar base s 90 := by
  have op : instructions[90]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 0 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt91 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 91)) (_grant : allowed s 91) :
    (program base).evalInst (instructions[91]'(by decide)) s = scalar base s 91 := by
  have op : instructions[91]'(by decide) = .bCond .EQ (460) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt92 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 92)) (_grant : allowed s 92) :
    (program base).evalInst (instructions[92]'(by decide)) s = scalar base s 92 := by
  have op : instructions[92]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 88 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt93 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 93)) (_grant : allowed s 93) :
    (program base).evalInst (instructions[93]'(by decide)) s = scalar base s 93 := by
  have op : instructions[93]'(by decide) = .addSubImm .W64 .ADD .x2 .sp 96 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt94 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 94)) (_grant : allowed s 94) :
    (program base).evalInst (instructions[94]'(by decide)) s = scalar base s 94 := by
  have op : instructions[94]'(by decide) = .bl (-85800) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt95 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 95)) (_grant : allowed s 95) :
    (program base).evalInst (instructions[95]'(by decide)) s = scalar base s 95 := by
  have op : instructions[95]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt96 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 96)) (_grant : allowed s 96) :
    (program base).evalInst (instructions[96]'(by decide)) s = scalar base s 96 := by
  have op : instructions[96]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .sp 48) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt97 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 97)) (_grant : allowed s 97) :
    (program base).evalInst (instructions[97]'(by decide)) s = scalar base s 97 := by
  have op : instructions[97]'(by decide) = .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt98 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 98)) (_grant : allowed s 98) :
    (program base).evalInst (instructions[98]'(by decide)) s = scalar base s 98 := by
  have op : instructions[98]'(by decide) = .ldr .W64 .X64 false .x3 (.Offset .sp 96) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt99 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 99)) (_grant : allowed s 99) :
    (program base).evalInst (instructions[99]'(by decide)) s = scalar base s 99 := by
  have op : instructions[99]'(by decide) = .str .W64 .x3 (.Offset .x4 1464) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt100 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 100)) (_grant : allowed s 100) :
    (program base).evalInst (instructions[100]'(by decide)) s = scalar base s 100 := by
  have op : instructions[100]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .sp 88) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt101 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 101)) (_grant : allowed s 101) :
    (program base).evalInst (instructions[101]'(by decide)) s = scalar base s 101 := by
  have op : instructions[101]'(by decide) = .addSubShift .W64 .ADD .x5 .x5 .x0 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt102 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 102)) (_grant : allowed s 102) :
    (program base).evalInst (instructions[102]'(by decide)) s = scalar base s 102 := by
  have op : instructions[102]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .sp 40) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt103 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 103)) (_grant : allowed s 103) :
    (program base).evalInst (instructions[103]'(by decide)) s = scalar base s 103 := by
  have op : instructions[103]'(by decide) = .ldr .W64 .X64 false .x7 (.Offset .sp 104) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt104 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 104)) (_grant : allowed s 104) :
    (program base).evalInst (instructions[104]'(by decide)) s = scalar base s 104 := by
  have op : instructions[104]'(by decide) = .addSubImm .W64 .SUBS .xzr .x7 0 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt105 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 105)) (_grant : allowed s 105) :
    (program base).evalInst (instructions[105]'(by decide)) s = scalar base s 105 := by
  have op : instructions[105]'(by decide) = .bCond .NE (36) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt106 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 106)) (_grant : allowed s 106) :
    (program base).evalInst (instructions[106]'(by decide)) s = scalar base s 106 := by
  have op : instructions[106]'(by decide) = .ldr .W64 .X64 false .x7 (.Offset .x5 72) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt107 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 107)) (_grant : allowed s 107) :
    (program base).evalInst (instructions[107]'(by decide)) s = scalar base s 107 := by
  have op : instructions[107]'(by decide) = .addSubShift .W64 .SUBS .xzr .x7 .x6 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

theorem evalScalar2 (base : Word) (s : State) (i : Fin 263)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 72 ≤ i.val ∧ i.val < 108) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 263 at hi
  change 72 ≤ i ∧ i < 108 at range
  have idx : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt72 base s pc grant
  · exact evalAt73 base s pc grant
  · exact evalAt74 base s pc grant
  · exact evalAt75 base s pc grant
  · exact evalAt76 base s pc grant
  · exact evalAt77 base s pc grant
  · exact evalAt78 base s pc grant
  · exact evalAt79 base s pc grant
  · exact evalAt80 base s pc grant
  · exact evalAt81 base s pc grant
  · exact evalAt82 base s pc grant
  · exact evalAt83 base s pc grant
  · exact evalAt84 base s pc grant
  · exact evalAt85 base s pc grant
  · exact evalAt86 base s pc grant
  · exact evalAt87 base s pc grant
  · exact evalAt88 base s pc grant
  · exact evalAt89 base s pc grant
  · exact evalAt90 base s pc grant
  · exact evalAt91 base s pc grant
  · exact evalAt92 base s pc grant
  · exact evalAt93 base s pc grant
  · exact evalAt94 base s pc grant
  · exact evalAt95 base s pc grant
  · exact evalAt96 base s pc grant
  · exact evalAt97 base s pc grant
  · exact evalAt98 base s pc grant
  · exact evalAt99 base s pc grant
  · exact evalAt100 base s pc grant
  · exact evalAt101 base s pc grant
  · exact evalAt102 base s pc grant
  · exact evalAt103 base s pc grant
  · exact evalAt104 base s pc grant
  · exact evalAt105 base s pc grant
  · exact evalAt106 base s pc grant
  · exact evalAt107 base s pc grant

end Libp2p.YamuxFrame.ARM64
