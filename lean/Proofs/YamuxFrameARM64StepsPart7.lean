import Proofs.YamuxFrameARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt252 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 252)) (_grant : allowed s 252) :
    (program base).evalInst (instructions[252]'(by decide)) s = scalar base s 252 := by
  have op : instructions[252]'(by decide) = .addSubImm .W64 .ADD .x6 .x6 1 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt253 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 253)) (_grant : allowed s 253) :
    (program base).evalInst (instructions[253]'(by decide)) s = scalar base s 253 := by
  have op : instructions[253]'(by decide) = .str .W64 .x6 (.Offset .x4 1496) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt254 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 254)) (_grant : allowed s 254) :
    (program base).evalInst (instructions[254]'(by decide)) s = scalar base s 254 := by
  have op : instructions[254]'(by decide) = .b (24) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt255 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 255)) (_grant : allowed s 255) :
    (program base).evalInst (instructions[255]'(by decide)) s = scalar base s 255 := by
  have op : instructions[255]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt256 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 256)) (_grant : allowed s 256) :
    (program base).evalInst (instructions[256]'(by decide)) s = scalar base s 256 := by
  have op : instructions[256]'(by decide) = .ldr .W64 .X64 false .x1 (.Offset .sp 56) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt257 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 257)) (_grant : allowed s 257) :
    (program base).evalInst (instructions[257]'(by decide)) s = scalar base s 257 := by
  have op : instructions[257]'(by decide) = .ldr .W64 .X64 false .x2 (.Offset .sp 24) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt258 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 258)) (_grant : allowed s 258) :
    (program base).evalInst (instructions[258]'(by decide)) s = scalar base s 258 := by
  have op : instructions[258]'(by decide) = .ldr .W64 .X64 false .x3 (.Offset .sp 32) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt259 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 259)) (_grant : allowed s 259) :
    (program base).evalInst (instructions[259]'(by decide)) s = scalar base s 259 := by
  have op : instructions[259]'(by decide) = .bl (-79084) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt260 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 260)) (_grant : allowed s 260) :
    (program base).evalInst (instructions[260]'(by decide)) s = scalar base s 260 := by
  have op : instructions[260]'(by decide) = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt261 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 261)) (_grant : allowed s 261) :
    (program base).evalInst (instructions[261]'(by decide)) s = scalar base s 261 := by
  have op : instructions[261]'(by decide) = .ldp .W64 false .x29 .lr (.PostIndex .sp 256) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt262 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 262)) (_grant : allowed s 262) :
    (program base).evalInst (instructions[262]'(by decide)) s = scalar base s 262 := by
  have op : instructions[262]'(by decide) = .ret .lr := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

theorem evalScalar7 (base : Word) (s : State) (i : Fin 263)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 252 ≤ i.val ∧ i.val < 263) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 263 at hi
  change 252 ≤ i ∧ i < 263 at range
  have idx : i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt252 base s pc grant
  · exact evalAt253 base s pc grant
  · exact evalAt254 base s pc grant
  · exact evalAt255 base s pc grant
  · exact evalAt256 base s pc grant
  · exact evalAt257 base s pc grant
  · exact evalAt258 base s pc grant
  · exact evalAt259 base s pc grant
  · exact evalAt260 base s pc grant
  · exact evalAt261 base s pc grant
  · exact evalAt262 base s pc grant

end Libp2p.YamuxFrame.ARM64
