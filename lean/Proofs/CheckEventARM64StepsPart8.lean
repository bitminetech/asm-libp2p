import Proofs.CheckEventARM64Scalar
namespace Libp2p.CheckEvent.ARM64
open Arm64
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option linter.unusedSimpArgs false

private theorem evalAt288 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 288)) (_grant : allowed s 288) :
    (program base).evalInst (instructions[288]'(by decide)) s = scalar base s 288 := by
  have op : instructions[288]'(by decide) = .bCond .NE (72) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt289 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 289)) (_grant : allowed s 289) :
    (program base).evalInst (instructions[289]'(by decide)) s = scalar base s 289 := by
  have op : instructions[289]'(by decide) = .addSubImm .W64 .SUBS .xzr .x3 64 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt290 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 290)) (_grant : allowed s 290) :
    (program base).evalInst (instructions[290]'(by decide)) s = scalar base s 290 := by
  have op : instructions[290]'(by decide) = .bCond .CC (64) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt291 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 291)) (_grant : allowed s 291) :
    (program base).evalInst (instructions[291]'(by decide)) s = scalar base s 291 := by
  have op : instructions[291]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x2 1520) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt292 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 292)) (_grant : allowed s 292) :
    (program base).evalInst (instructions[292]'(by decide)) s = scalar base s 292 := by
  have op : instructions[292]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 0 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt293 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 293)) (_grant : allowed s 293) :
    (program base).evalInst (instructions[293]'(by decide)) s = scalar base s 293 := by
  have op : instructions[293]'(by decide) = .bCond .EQ (52) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt294 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 294)) (_grant : allowed s 294) :
    (program base).evalInst (instructions[294]'(by decide)) s = scalar base s 294 := by
  have op : instructions[294]'(by decide) = .moveWide .W64 .MOVZ .x9 1 16 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt295 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 295)) (_grant : allowed s 295) :
    (program base).evalInst (instructions[295]'(by decide)) s = scalar base s 295 := by
  have op : instructions[295]'(by decide) = .addSubImm .W64 .ADD .x9 .x9 65 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt296 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 296)) (_grant : allowed s 296) :
    (program base).evalInst (instructions[296]'(by decide)) s = scalar base s 296 := by
  have op : instructions[296]'(by decide) = .addSubShift .W64 .SUBS .xzr .x3 .x9 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt297 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 297)) (_grant : allowed s 297) :
    (program base).evalInst (instructions[297]'(by decide)) s = scalar base s 297 := by
  have op : instructions[297]'(by decide) = .bCond .CS (36) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt298 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 298)) (_grant : allowed s 298) :
    (program base).evalInst (instructions[298]'(by decide)) s = scalar base s 298 := by
  have op : instructions[298]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x0 56) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt299 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 299)) (_grant : allowed s 299) :
    (program base).evalInst (instructions[299]'(by decide)) s = scalar base s 299 := by
  have op : instructions[299]'(by decide) = .moveWide .W64 .MOVZ .x9 1 16 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt300 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 300)) (_grant : allowed s 300) :
    (program base).evalInst (instructions[300]'(by decide)) s = scalar base s 300 := by
  have op : instructions[300]'(by decide) = .addSubShift .W64 .SUBS .xzr .x5 .x9 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt301 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 301)) (_grant : allowed s 301) :
    (program base).evalInst (instructions[301]'(by decide)) s = scalar base s 301 := by
  have op : instructions[301]'(by decide) = .bCond .CS (20) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt302 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 302)) (_grant : allowed s 302) :
    (program base).evalInst (instructions[302]'(by decide)) s = scalar base s 302 := by
  have op : instructions[302]'(by decide) = .addSubImm .W64 .SUB .x6 .x3 64 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt303 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 303)) (_grant : allowed s 303) :
    (program base).evalInst (instructions[303]'(by decide)) s = scalar base s 303 := by
  have op : instructions[303]'(by decide) = .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt304 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 304)) (_grant : allowed s 304) :
    (program base).evalInst (instructions[304]'(by decide)) s = scalar base s 304 := by
  have op : instructions[304]'(by decide) = .bCond .CC (8) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt305 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 305)) (_grant : allowed s 305) :
    (program base).evalInst (instructions[305]'(by decide)) s = scalar base s 305 := by
  have op : instructions[305]'(by decide) = .b (20) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt306 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 306)) (_grant : allowed s 306) :
    (program base).evalInst (instructions[306]'(by decide)) s = scalar base s 306 := by
  have op : instructions[306]'(by decide) = .moveWide .W64 .MOVZ .x0 2 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt307 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 307)) (_grant : allowed s 307) :
    (program base).evalInst (instructions[307]'(by decide)) s = scalar base s 307 := by
  have op : instructions[307]'(by decide) = .b (20) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt308 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 308)) (_grant : allowed s 308) :
    (program base).evalInst (instructions[308]'(by decide)) s = scalar base s 308 := by
  have op : instructions[308]'(by decide) = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt309 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 309)) (_grant : allowed s 309) :
    (program base).evalInst (instructions[309]'(by decide)) s = scalar base s 309 := by
  have op : instructions[309]'(by decide) = .b (12) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt310 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 310)) (_grant : allowed s 310) :
    (program base).evalInst (instructions[310]'(by decide)) s = scalar base s 310 := by
  have op : instructions[310]'(by decide) = .addSubImm .W64 .ADD .x0 .x0 24 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt311 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 311)) (_grant : allowed s 311) :
    (program base).evalInst (instructions[311]'(by decide)) s = scalar base s 311 := by
  have op : instructions[311]'(by decide) = .bl (20) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt312 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 312)) (_grant : allowed s 312) :
    (program base).evalInst (instructions[312]'(by decide)) s = scalar base s 312 := by
  have op : instructions[312]'(by decide) = .ldp .W64 false .x29 .lr (.PostIndex .sp 16) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt313 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 313)) (_grant : allowed s 313) :
    (program base).evalInst (instructions[313]'(by decide)) s = scalar base s 313 := by
  have op : instructions[313]'(by decide) = .ret .lr := rfl
  rw [op]
  check_event_scalar _pc _grant s

theorem evalScalar8 (base : Word) (s : State) (i : Fin 314)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 288 ≤ i.val ∧ i.val < 314) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change 288 ≤ i ∧ i < 314 at range
  have idx : i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 ∨ i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt288 base s pc grant
  · exact evalAt289 base s pc grant
  · exact evalAt290 base s pc grant
  · exact evalAt291 base s pc grant
  · exact evalAt292 base s pc grant
  · exact evalAt293 base s pc grant
  · exact evalAt294 base s pc grant
  · exact evalAt295 base s pc grant
  · exact evalAt296 base s pc grant
  · exact evalAt297 base s pc grant
  · exact evalAt298 base s pc grant
  · exact evalAt299 base s pc grant
  · exact evalAt300 base s pc grant
  · exact evalAt301 base s pc grant
  · exact evalAt302 base s pc grant
  · exact evalAt303 base s pc grant
  · exact evalAt304 base s pc grant
  · exact evalAt305 base s pc grant
  · exact evalAt306 base s pc grant
  · exact evalAt307 base s pc grant
  · exact evalAt308 base s pc grant
  · exact evalAt309 base s pc grant
  · exact evalAt310 base s pc grant
  · exact evalAt311 base s pc grant
  · exact evalAt312 base s pc grant
  · exact evalAt313 base s pc grant

end Libp2p.CheckEvent.ARM64
