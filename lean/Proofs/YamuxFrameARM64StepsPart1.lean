import Proofs.YamuxFrameARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt36 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 36)) (_grant : allowed s 36) :
    (program base).evalInst (instructions[36]'(by decide)) s = scalar base s 36 := by
  have op : instructions[36]'(by decide) = .logicalShift .W64 .ORR .x6 .xzr .x7 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt37 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 37)) (_grant : allowed s 37) :
    (program base).evalInst (instructions[37]'(by decide)) s = scalar base s 37 := by
  have op : instructions[37]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 48 63 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt38 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 38)) (_grant : allowed s 38) :
    (program base).evalInst (instructions[38]'(by decide)) s = scalar base s 38 := by
  have op : instructions[38]'(by decide) = .logicalImm .W64 .AND .x6 .x6 255 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt39 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 39)) (_grant : allowed s 39) :
    (program base).evalInst (instructions[39]'(by decide)) s = scalar base s 39 := by
  have op : instructions[39]'(by decide) = .logicalShift .W64 .ORR .x5 .x5 .x6 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt40 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 40)) (_grant : allowed s 40) :
    (program base).evalInst (instructions[40]'(by decide)) s = scalar base s 40 := by
  have op : instructions[40]'(by decide) = .bitfield .W64 .UBFM .x5 .x5 56 55 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt41 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 41)) (_grant : allowed s 41) :
    (program base).evalInst (instructions[41]'(by decide)) s = scalar base s 41 := by
  have op : instructions[41]'(by decide) = .logicalShift .W64 .ORR .x6 .xzr .x7 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt42 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 42)) (_grant : allowed s 42) :
    (program base).evalInst (instructions[42]'(by decide)) s = scalar base s 42 := by
  have op : instructions[42]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 56 63 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt43 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 43)) (_grant : allowed s 43) :
    (program base).evalInst (instructions[43]'(by decide)) s = scalar base s 43 := by
  have op : instructions[43]'(by decide) = .logicalShift .W64 .ORR .x5 .x5 .x6 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt44 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 44)) (_grant : allowed s 44) :
    (program base).evalInst (instructions[44]'(by decide)) s = scalar base s 44 := by
  have op : instructions[44]'(by decide) = .str .W64 .x5 (.Offset .sp 72) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt45 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 45)) (_grant : allowed s 45) :
    (program base).evalInst (instructions[45]'(by decide)) s = scalar base s 45 := by
  have op : instructions[45]'(by decide) = .ldr .W64 .X64 false .x7 (.Offset .x4 1440) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt46 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 46)) (_grant : allowed s 46) :
    (program base).evalInst (instructions[46]'(by decide)) s = scalar base s 46 := by
  have op : instructions[46]'(by decide) = .logicalShift .W64 .ORR .x5 .xzr .x7 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt47 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 47)) (_grant : allowed s 47) :
    (program base).evalInst (instructions[47]'(by decide)) s = scalar base s 47 := by
  have op : instructions[47]'(by decide) = .logicalImm .W64 .AND .x5 .x5 255 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt48 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 48)) (_grant : allowed s 48) :
    (program base).evalInst (instructions[48]'(by decide)) s = scalar base s 48 := by
  have op : instructions[48]'(by decide) = .bitfield .W64 .UBFM .x5 .x5 56 55 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt49 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 49)) (_grant : allowed s 49) :
    (program base).evalInst (instructions[49]'(by decide)) s = scalar base s 49 := by
  have op : instructions[49]'(by decide) = .logicalShift .W64 .ORR .x6 .xzr .x7 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt50 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 50)) (_grant : allowed s 50) :
    (program base).evalInst (instructions[50]'(by decide)) s = scalar base s 50 := by
  have op : instructions[50]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 8 63 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt51 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 51)) (_grant : allowed s 51) :
    (program base).evalInst (instructions[51]'(by decide)) s = scalar base s 51 := by
  have op : instructions[51]'(by decide) = .logicalImm .W64 .AND .x6 .x6 255 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt52 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 52)) (_grant : allowed s 52) :
    (program base).evalInst (instructions[52]'(by decide)) s = scalar base s 52 := by
  have op : instructions[52]'(by decide) = .logicalShift .W64 .ORR .x5 .x5 .x6 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt53 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 53)) (_grant : allowed s 53) :
    (program base).evalInst (instructions[53]'(by decide)) s = scalar base s 53 := by
  have op : instructions[53]'(by decide) = .bitfield .W64 .UBFM .x5 .x5 56 55 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt54 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 54)) (_grant : allowed s 54) :
    (program base).evalInst (instructions[54]'(by decide)) s = scalar base s 54 := by
  have op : instructions[54]'(by decide) = .logicalShift .W64 .ORR .x6 .xzr .x7 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt55 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 55)) (_grant : allowed s 55) :
    (program base).evalInst (instructions[55]'(by decide)) s = scalar base s 55 := by
  have op : instructions[55]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 16 63 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt56 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 56)) (_grant : allowed s 56) :
    (program base).evalInst (instructions[56]'(by decide)) s = scalar base s 56 := by
  have op : instructions[56]'(by decide) = .logicalImm .W64 .AND .x6 .x6 255 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt57 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 57)) (_grant : allowed s 57) :
    (program base).evalInst (instructions[57]'(by decide)) s = scalar base s 57 := by
  have op : instructions[57]'(by decide) = .logicalShift .W64 .ORR .x5 .x5 .x6 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt58 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 58)) (_grant : allowed s 58) :
    (program base).evalInst (instructions[58]'(by decide)) s = scalar base s 58 := by
  have op : instructions[58]'(by decide) = .bitfield .W64 .UBFM .x5 .x5 56 55 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt59 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 59)) (_grant : allowed s 59) :
    (program base).evalInst (instructions[59]'(by decide)) s = scalar base s 59 := by
  have op : instructions[59]'(by decide) = .logicalShift .W64 .ORR .x6 .xzr .x7 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt60 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 60)) (_grant : allowed s 60) :
    (program base).evalInst (instructions[60]'(by decide)) s = scalar base s 60 := by
  have op : instructions[60]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 24 63 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt61 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 61)) (_grant : allowed s 61) :
    (program base).evalInst (instructions[61]'(by decide)) s = scalar base s 61 := by
  have op : instructions[61]'(by decide) = .logicalImm .W64 .AND .x6 .x6 255 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt62 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 62)) (_grant : allowed s 62) :
    (program base).evalInst (instructions[62]'(by decide)) s = scalar base s 62 := by
  have op : instructions[62]'(by decide) = .logicalShift .W64 .ORR .x5 .x5 .x6 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt63 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 63)) (_grant : allowed s 63) :
    (program base).evalInst (instructions[63]'(by decide)) s = scalar base s 63 := by
  have op : instructions[63]'(by decide) = .str .W64 .x5 (.Offset .sp 40) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt64 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 64)) (_grant : allowed s 64) :
    (program base).evalInst (instructions[64]'(by decide)) s = scalar base s 64 := by
  have op : instructions[64]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .sp 104) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt65 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 65)) (_grant : allowed s 65) :
    (program base).evalInst (instructions[65]'(by decide)) s = scalar base s 65 := by
  have op : instructions[65]'(by decide) = .addSubImm .W64 .SUBS .xzr .x6 2 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt66 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 66)) (_grant : allowed s 66) :
    (program base).evalInst (instructions[66]'(by decide)) s = scalar base s 66 := by
  have op : instructions[66]'(by decide) = .bCond .EQ (592) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt67 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 67)) (_grant : allowed s 67) :
    (program base).evalInst (instructions[67]'(by decide)) s = scalar base s 67 := by
  have op : instructions[67]'(by decide) = .addSubImm .W64 .SUBS .xzr .x6 2 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt68 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 68)) (_grant : allowed s 68) :
    (program base).evalInst (instructions[68]'(by decide)) s = scalar base s 68 := by
  have op : instructions[68]'(by decide) = .bCond .CS (748) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt69 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 69)) (_grant : allowed s 69) :
    (program base).evalInst (instructions[69]'(by decide)) s = scalar base s 69 := by
  have op : instructions[69]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .sp 72) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt70 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 70)) (_grant : allowed s 70) :
    (program base).evalInst (instructions[70]'(by decide)) s = scalar base s 70 := by
  have op : instructions[70]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 0 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt71 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 71)) (_grant : allowed s 71) :
    (program base).evalInst (instructions[71]'(by decide)) s = scalar base s 71 := by
  have op : instructions[71]'(by decide) = .bCond .EQ (736) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

theorem evalScalar1 (base : Word) (s : State) (i : Fin 263)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 36 ≤ i.val ∧ i.val < 72) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 263 at hi
  change 36 ≤ i ∧ i < 72 at range
  have idx : i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt36 base s pc grant
  · exact evalAt37 base s pc grant
  · exact evalAt38 base s pc grant
  · exact evalAt39 base s pc grant
  · exact evalAt40 base s pc grant
  · exact evalAt41 base s pc grant
  · exact evalAt42 base s pc grant
  · exact evalAt43 base s pc grant
  · exact evalAt44 base s pc grant
  · exact evalAt45 base s pc grant
  · exact evalAt46 base s pc grant
  · exact evalAt47 base s pc grant
  · exact evalAt48 base s pc grant
  · exact evalAt49 base s pc grant
  · exact evalAt50 base s pc grant
  · exact evalAt51 base s pc grant
  · exact evalAt52 base s pc grant
  · exact evalAt53 base s pc grant
  · exact evalAt54 base s pc grant
  · exact evalAt55 base s pc grant
  · exact evalAt56 base s pc grant
  · exact evalAt57 base s pc grant
  · exact evalAt58 base s pc grant
  · exact evalAt59 base s pc grant
  · exact evalAt60 base s pc grant
  · exact evalAt61 base s pc grant
  · exact evalAt62 base s pc grant
  · exact evalAt63 base s pc grant
  · exact evalAt64 base s pc grant
  · exact evalAt65 base s pc grant
  · exact evalAt66 base s pc grant
  · exact evalAt67 base s pc grant
  · exact evalAt68 base s pc grant
  · exact evalAt69 base s pc grant
  · exact evalAt70 base s pc grant
  · exact evalAt71 base s pc grant

end Libp2p.YamuxFrame.ARM64
