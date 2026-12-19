import Proofs.ConnTeardownARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt180 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 180)) (_grant : allowed s 180) :
    (program base).evalInst (instructions[180]'(by decide)) s = scalar base s 180 := by
  have op : instructions[180]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 24) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt181 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 181)) (_grant : allowed s 181) :
    (program base).evalInst (instructions[181]'(by decide)) s = scalar base s 181 := by
  have op : instructions[181]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 64 false := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt182 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 182)) (_grant : allowed s 182) :
    (program base).evalInst (instructions[182]'(by decide)) s = scalar base s 182 := by
  have op : instructions[182]'(by decide) = .bl (-106888) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt183 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 183)) (_grant : allowed s 183) :
    (program base).evalInst (instructions[183]'(by decide)) s = scalar base s 183 := by
  have op : instructions[183]'(by decide) = .addSubImm .W64 .SUBS .xzr .x0 0 false := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt184 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 184)) (_grant : allowed s 184) :
    (program base).evalInst (instructions[184]'(by decide)) s = scalar base s 184 := by
  have op : instructions[184]'(by decide) = .bCond .NE (56) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt185 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 185)) (_grant : allowed s 185) :
    (program base).evalInst (instructions[185]'(by decide)) s = scalar base s 185 := by
  have op : instructions[185]'(by decide) = .ldr .W64 .X64 false .x3 (.Offset .sp 24) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt186 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 186)) (_grant : allowed s 186) :
    (program base).evalInst (instructions[186]'(by decide)) s = scalar base s 186 := by
  have op : instructions[186]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x3 8) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt187 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 187)) (_grant : allowed s 187) :
    (program base).evalInst (instructions[187]'(by decide)) s = scalar base s 187 := by
  have op : instructions[187]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x3 16) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt188 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 188)) (_grant : allowed s 188) :
    (program base).evalInst (instructions[188]'(by decide)) s = scalar base s 188 := by
  have op : instructions[188]'(by decide) = .addSubShift .W64 .ADD .x3 .x3 .x5 .LSL 0 := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt189 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 189)) (_grant : allowed s 189) :
    (program base).evalInst (instructions[189]'(by decide)) s = scalar base s 189 := by
  have op : instructions[189]'(by decide) = .addSubShift .W64 .ADD .x3 .x3 .x6 .LSL 0 := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt190 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 190)) (_grant : allowed s 190) :
    (program base).evalInst (instructions[190]'(by decide)) s = scalar base s 190 := by
  have op : instructions[190]'(by decide) = .addSubImm .W64 .SUB .x3 .x3 32 false := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt191 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 191)) (_grant : allowed s 191) :
    (program base).evalInst (instructions[191]'(by decide)) s = scalar base s 191 := by
  have op : instructions[191]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt192 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 192)) (_grant : allowed s 192) :
    (program base).evalInst (instructions[192]'(by decide)) s = scalar base s 192 := by
  have op : instructions[192]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .sp 48) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt193 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 193)) (_grant : allowed s 193) :
    (program base).evalInst (instructions[193]'(by decide)) s = scalar base s 193 := by
  have op : instructions[193]'(by decide) = .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0 := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt194 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 194)) (_grant : allowed s 194) :
    (program base).evalInst (instructions[194]'(by decide)) s = scalar base s 194 := by
  have op : instructions[194]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x4 24) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt195 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 195)) (_grant : allowed s 195) :
    (program base).evalInst (instructions[195]'(by decide)) s = scalar base s 195 := by
  have op : instructions[195]'(by decide) = .str .W64 .x5 (.Offset .x3 16) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt196 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 196)) (_grant : allowed s 196) :
    (program base).evalInst (instructions[196]'(by decide)) s = scalar base s 196 := by
  have op : instructions[196]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .sp 40) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt197 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 197)) (_grant : allowed s 197) :
    (program base).evalInst (instructions[197]'(by decide)) s = scalar base s 197 := by
  have op : instructions[197]'(by decide) = .str .W64 .x5 (.Offset .x3 24) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt198 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 198)) (_grant : allowed s 198) :
    (program base).evalInst (instructions[198]'(by decide)) s = scalar base s 198 := by
  have op : instructions[198]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt199 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 199)) (_grant : allowed s 199) :
    (program base).evalInst (instructions[199]'(by decide)) s = scalar base s 199 := by
  have op : instructions[199]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .sp 48) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt200 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 200)) (_grant : allowed s 200) :
    (program base).evalInst (instructions[200]'(by decide)) s = scalar base s 200 := by
  have op : instructions[200]'(by decide) = .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0 := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt201 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 201)) (_grant : allowed s 201) :
    (program base).evalInst (instructions[201]'(by decide)) s = scalar base s 201 := by
  have op : instructions[201]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x4 128) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt202 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 202)) (_grant : allowed s 202) :
    (program base).evalInst (instructions[202]'(by decide)) s = scalar base s 202 := by
  have op : instructions[202]'(by decide) = .str .W64 .x5 (.Offset .sp 64) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt203 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 203)) (_grant : allowed s 203) :
    (program base).evalInst (instructions[203]'(by decide)) s = scalar base s 203 := by
  have op : instructions[203]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 64 false := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt204 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 204)) (_grant : allowed s 204) :
    (program base).evalInst (instructions[204]'(by decide)) s = scalar base s 204 := by
  have op : instructions[204]'(by decide) = .bl (-107888) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt205 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 205)) (_grant : allowed s 205) :
    (program base).evalInst (instructions[205]'(by decide)) s = scalar base s 205 := by
  have op : instructions[205]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt206 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 206)) (_grant : allowed s 206) :
    (program base).evalInst (instructions[206]'(by decide)) s = scalar base s 206 := by
  have op : instructions[206]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .sp 48) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt207 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 207)) (_grant : allowed s 207) :
    (program base).evalInst (instructions[207]'(by decide)) s = scalar base s 207 := by
  have op : instructions[207]'(by decide) = .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0 := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt208 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 208)) (_grant : allowed s 208) :
    (program base).evalInst (instructions[208]'(by decide)) s = scalar base s 208 := by
  have op : instructions[208]'(by decide) = .moveWide .W64 .MOVZ .x5 0 0 := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt209 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 209)) (_grant : allowed s 209) :
    (program base).evalInst (instructions[209]'(by decide)) s = scalar base s 209 := by
  have op : instructions[209]'(by decide) = .str .W64 .x5 (.Offset .x4 128) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt210 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 210)) (_grant : allowed s 210) :
    (program base).evalInst (instructions[210]'(by decide)) s = scalar base s 210 := by
  have op : instructions[210]'(by decide) = .str .W64 .x5 (.Offset .x4 136) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt211 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 211)) (_grant : allowed s 211) :
    (program base).evalInst (instructions[211]'(by decide)) s = scalar base s 211 := by
  have op : instructions[211]'(by decide) = .str .W64 .x5 (.Offset .x4 152) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt212 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 212)) (_grant : allowed s 212) :
    (program base).evalInst (instructions[212]'(by decide)) s = scalar base s 212 := by
  have op : instructions[212]'(by decide) = .str .W64 .x5 (.Offset .x4 1624) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt213 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 213)) (_grant : allowed s 213) :
    (program base).evalInst (instructions[213]'(by decide)) s = scalar base s 213 := by
  have op : instructions[213]'(by decide) = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt214 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 214)) (_grant : allowed s 214) :
    (program base).evalInst (instructions[214]'(by decide)) s = scalar base s 214 := by
  have op : instructions[214]'(by decide) = .ldp .W64 false .x29 .lr (.PostIndex .sp 240) := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

private theorem evalAt215 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 215)) (_grant : allowed s 215) :
    (program base).evalInst (instructions[215]'(by decide)) s = scalar base s 215 := by
  have op : instructions[215]'(by decide) = .ret .lr := rfl
  rw [op]
  check_teardown_scalar _pc _grant s

theorem evalScalar5 (base : Word) (s : State) (i : Fin 216)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 180 ≤ i.val ∧ i.val < 216) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 216 at hi
  change 180 ≤ i ∧ i < 216 at range
  have idx : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact evalAt195 base s pc grant
  · exact evalAt196 base s pc grant
  · exact evalAt197 base s pc grant
  · exact evalAt198 base s pc grant
  · exact evalAt199 base s pc grant
  · exact evalAt200 base s pc grant
  · exact evalAt201 base s pc grant
  · exact evalAt202 base s pc grant
  · exact evalAt203 base s pc grant
  · exact evalAt204 base s pc grant
  · exact evalAt205 base s pc grant
  · exact evalAt206 base s pc grant
  · exact evalAt207 base s pc grant
  · exact evalAt208 base s pc grant
  · exact evalAt209 base s pc grant
  · exact evalAt210 base s pc grant
  · exact evalAt211 base s pc grant
  · exact evalAt212 base s pc grant
  · exact evalAt213 base s pc grant
  · exact evalAt214 base s pc grant
  · exact evalAt215 base s pc grant

end Libp2p.ConnTeardown.ARM64
