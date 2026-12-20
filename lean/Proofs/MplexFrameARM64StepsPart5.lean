import Proofs.MplexFrameARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt180 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 180)) (_grant : allowed s 180) :
    (program base).evalInst (instructions[180]'(by decide)) s = scalar base s 180 := by
  have op : instructions[180]'(by decide) = .str .W64 .x7 (.Offset .sp 208) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt181 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 181)) (_grant : allowed s 181) :
    (program base).evalInst (instructions[181]'(by decide)) s = scalar base s 181 := by
  have op : instructions[181]'(by decide) = .ldr .W64 .X64 false .x7 (.Offset .x6 72) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt182 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 182)) (_grant : allowed s 182) :
    (program base).evalInst (instructions[182]'(by decide)) s = scalar base s 182 := by
  have op : instructions[182]'(by decide) = .str .W64 .x7 (.Offset .sp 216) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt183 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 183)) (_grant : allowed s 183) :
    (program base).evalInst (instructions[183]'(by decide)) s = scalar base s 183 := by
  have op : instructions[183]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 64 false := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt184 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 184)) (_grant : allowed s 184) :
    (program base).evalInst (instructions[184]'(by decide)) s = scalar base s 184 := by
  have op : instructions[184]'(by decide) = .ldr .W64 .X64 false .x2 (.Offset .sp 24) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt185 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 185)) (_grant : allowed s 185) :
    (program base).evalInst (instructions[185]'(by decide)) s = scalar base s 185 := by
  have op : instructions[185]'(by decide) = .bl (-11636) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt186 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 186)) (_grant : allowed s 186) :
    (program base).evalInst (instructions[186]'(by decide)) s = scalar base s 186 := by
  have op : instructions[186]'(by decide) = .b (24) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt187 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 187)) (_grant : allowed s 187) :
    (program base).evalInst (instructions[187]'(by decide)) s = scalar base s 187 := by
  have op : instructions[187]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt188 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 188)) (_grant : allowed s 188) :
    (program base).evalInst (instructions[188]'(by decide)) s = scalar base s 188 := by
  have op : instructions[188]'(by decide) = .ldr .W64 .X64 false .x1 (.Offset .sp 56) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt189 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 189)) (_grant : allowed s 189) :
    (program base).evalInst (instructions[189]'(by decide)) s = scalar base s 189 := by
  have op : instructions[189]'(by decide) = .ldr .W64 .X64 false .x2 (.Offset .sp 24) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt190 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 190)) (_grant : allowed s 190) :
    (program base).evalInst (instructions[190]'(by decide)) s = scalar base s 190 := by
  have op : instructions[190]'(by decide) = .ldr .W64 .X64 false .x3 (.Offset .sp 32) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt191 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 191)) (_grant : allowed s 191) :
    (program base).evalInst (instructions[191]'(by decide)) s = scalar base s 191 := by
  have op : instructions[191]'(by decide) = .bl (-80076) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt192 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 192)) (_grant : allowed s 192) :
    (program base).evalInst (instructions[192]'(by decide)) s = scalar base s 192 := by
  have op : instructions[192]'(by decide) = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt193 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 193)) (_grant : allowed s 193) :
    (program base).evalInst (instructions[193]'(by decide)) s = scalar base s 193 := by
  have op : instructions[193]'(by decide) = .ldp .W64 false .x29 .lr (.PostIndex .sp 256) := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

private theorem evalAt194 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 194)) (_grant : allowed s 194) :
    (program base).evalInst (instructions[194]'(by decide)) s = scalar base s 194 := by
  have op : instructions[194]'(by decide) = .ret .lr := rfl
  rw [op]
  check_mplex_frame_scalar _pc _grant s

theorem evalScalar5 (base : Word) (s : State) (i : Fin 195)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 180 ≤ i.val ∧ i.val < 195) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 195 at hi
  change 180 ≤ i ∧ i < 195 at range
  have idx : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt180 base s pc grant
  · exact evalAt181 base s pc grant
  · exact evalAt182 base s pc grant
  · exact evalAt183 base s pc grant
  · exact evalAt184 base s pc grant
  · exact evalAt185 base s pc grant
  · exact evalAt186 base s pc grant
  · exact evalAt187 base s pc grant
  · exact evalAt188 base s pc grant
  · exact evalAt189 base s pc grant
  · exact evalAt190 base s pc grant
  · exact evalAt191 base s pc grant
  · exact evalAt192 base s pc grant
  · exact evalAt193 base s pc grant
  · exact evalAt194 base s pc grant

end Libp2p.MplexFrame.ARM64
