import Proofs.CheckEventARM64Scalar
namespace Libp2p.CheckEvent.ARM64
open Arm64
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option linter.unusedSimpArgs false

private theorem evalAt252 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 252)) (_grant : allowed s 252) :
    (program base).evalInst (instructions[252]'(by decide)) s = scalar base s 252 := by
  have op : instructions[252]'(by decide) = .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt253 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 253)) (_grant : allowed s 253) :
    (program base).evalInst (instructions[253]'(by decide)) s = scalar base s 253 := by
  have op : instructions[253]'(by decide) = .bCond .CC (212) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt254 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 254)) (_grant : allowed s 254) :
    (program base).evalInst (instructions[254]'(by decide)) s = scalar base s 254 := by
  have op : instructions[254]'(by decide) = .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt255 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 255)) (_grant : allowed s 255) :
    (program base).evalInst (instructions[255]'(by decide)) s = scalar base s 255 := by
  have op : instructions[255]'(by decide) = .logicalImm .W64 .AND .x6 .x6 18446744073709551608 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt256 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 256)) (_grant : allowed s 256) :
    (program base).evalInst (instructions[256]'(by decide)) s = scalar base s 256 := by
  have op : instructions[256]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x0 40) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt257 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 257)) (_grant : allowed s 257) :
    (program base).evalInst (instructions[257]'(by decide)) s = scalar base s 257 := by
  have op : instructions[257]'(by decide) = .addSubShift .W64 .SUBS .xzr .x7 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt258 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 258)) (_grant : allowed s 258) :
    (program base).evalInst (instructions[258]'(by decide)) s = scalar base s 258 := by
  have op : instructions[258]'(by decide) = .bCond .CC (192) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt259 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 259)) (_grant : allowed s 259) :
    (program base).evalInst (instructions[259]'(by decide)) s = scalar base s 259 := by
  have op : instructions[259]'(by decide) = .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt260 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 260)) (_grant : allowed s 260) :
    (program base).evalInst (instructions[260]'(by decide)) s = scalar base s 260 := by
  have op : instructions[260]'(by decide) = .bCond .CC (184) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt261 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 261)) (_grant : allowed s 261) :
    (program base).evalInst (instructions[261]'(by decide)) s = scalar base s 261 := by
  have op : instructions[261]'(by decide) = .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt262 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 262)) (_grant : allowed s 262) :
    (program base).evalInst (instructions[262]'(by decide)) s = scalar base s 262 := by
  have op : instructions[262]'(by decide) = .logicalImm .W64 .AND .x6 .x6 18446744073709551608 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt263 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 263)) (_grant : allowed s 263) :
    (program base).evalInst (instructions[263]'(by decide)) s = scalar base s 263 := by
  have op : instructions[263]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x0 48) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt264 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 264)) (_grant : allowed s 264) :
    (program base).evalInst (instructions[264]'(by decide)) s = scalar base s 264 := by
  have op : instructions[264]'(by decide) = .addSubShift .W64 .SUBS .xzr .x7 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt265 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 265)) (_grant : allowed s 265) :
    (program base).evalInst (instructions[265]'(by decide)) s = scalar base s 265 := by
  have op : instructions[265]'(by decide) = .bCond .CC (164) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt266 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 266)) (_grant : allowed s 266) :
    (program base).evalInst (instructions[266]'(by decide)) s = scalar base s 266 := by
  have op : instructions[266]'(by decide) = .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt267 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 267)) (_grant : allowed s 267) :
    (program base).evalInst (instructions[267]'(by decide)) s = scalar base s 267 := by
  have op : instructions[267]'(by decide) = .bCond .CC (156) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt268 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 268)) (_grant : allowed s 268) :
    (program base).evalInst (instructions[268]'(by decide)) s = scalar base s 268 := by
  have op : instructions[268]'(by decide) = .b (160) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt269 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 269)) (_grant : allowed s 269) :
    (program base).evalInst (instructions[269]'(by decide)) s = scalar base s 269 := by
  have op : instructions[269]'(by decide) = .addSubImm .W64 .SUBS .xzr .x4 23 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt270 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 270)) (_grant : allowed s 270) :
    (program base).evalInst (instructions[270]'(by decide)) s = scalar base s 270 := by
  have op : instructions[270]'(by decide) = .bCond .NE (68) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt271 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 271)) (_grant : allowed s 271) :
    (program base).evalInst (instructions[271]'(by decide)) s = scalar base s 271 := by
  have op : instructions[271]'(by decide) = .addSubImm .W64 .SUBS .xzr .x3 40 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt272 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 272)) (_grant : allowed s 272) :
    (program base).evalInst (instructions[272]'(by decide)) s = scalar base s 272 := by
  have op : instructions[272]'(by decide) = .bCond .CC (136) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt273 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 273)) (_grant : allowed s 273) :
    (program base).evalInst (instructions[273]'(by decide)) s = scalar base s 273 := by
  have op : instructions[273]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x0 24) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt274 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 274)) (_grant : allowed s 274) :
    (program base).evalInst (instructions[274]'(by decide)) s = scalar base s 274 := by
  have op : instructions[274]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 1 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt275 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 275)) (_grant : allowed s 275) :
    (program base).evalInst (instructions[275]'(by decide)) s = scalar base s 275 := by
  have op : instructions[275]'(by decide) = .bCond .CC (124) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt276 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 276)) (_grant : allowed s 276) :
    (program base).evalInst (instructions[276]'(by decide)) s = scalar base s 276 := by
  have op : instructions[276]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 3 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt277 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 277)) (_grant : allowed s 277) :
    (program base).evalInst (instructions[277]'(by decide)) s = scalar base s 277 := by
  have op : instructions[277]'(by decide) = .bCond .CS (116) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt278 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 278)) (_grant : allowed s 278) :
    (program base).evalInst (instructions[278]'(by decide)) s = scalar base s 278 := by
  have op : instructions[278]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x0 32) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt279 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 279)) (_grant : allowed s 279) :
    (program base).evalInst (instructions[279]'(by decide)) s = scalar base s 279 := by
  have op : instructions[279]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 1 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt280 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 280)) (_grant : allowed s 280) :
    (program base).evalInst (instructions[280]'(by decide)) s = scalar base s 280 := by
  have op : instructions[280]'(by decide) = .bCond .CC (104) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt281 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 281)) (_grant : allowed s 281) :
    (program base).evalInst (instructions[281]'(by decide)) s = scalar base s 281 := by
  have op : instructions[281]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 257 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt282 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 282)) (_grant : allowed s 282) :
    (program base).evalInst (instructions[282]'(by decide)) s = scalar base s 282 := by
  have op : instructions[282]'(by decide) = .bCond .CS (96) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt283 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 283)) (_grant : allowed s 283) :
    (program base).evalInst (instructions[283]'(by decide)) s = scalar base s 283 := by
  have op : instructions[283]'(by decide) = .addSubImm .W64 .SUB .x6 .x3 40 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt284 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 284)) (_grant : allowed s 284) :
    (program base).evalInst (instructions[284]'(by decide)) s = scalar base s 284 := by
  have op : instructions[284]'(by decide) = .addSubShift .W64 .SUBS .xzr .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt285 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 285)) (_grant : allowed s 285) :
    (program base).evalInst (instructions[285]'(by decide)) s = scalar base s 285 := by
  have op : instructions[285]'(by decide) = .bCond .CC (84) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt286 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 286)) (_grant : allowed s 286) :
    (program base).evalInst (instructions[286]'(by decide)) s = scalar base s 286 := by
  have op : instructions[286]'(by decide) = .b (88) := rfl
  rw [op]
  check_event_scalar _pc _grant s

private theorem evalAt287 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 287)) (_grant : allowed s 287) :
    (program base).evalInst (instructions[287]'(by decide)) s = scalar base s 287 := by
  have op : instructions[287]'(by decide) = .addSubImm .W64 .SUBS .xzr .x4 24 false := rfl
  rw [op]
  check_event_scalar _pc _grant s

theorem evalScalar7 (base : Word) (s : State) (i : Fin 314)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 252 ≤ i.val ∧ i.val < 288) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change 252 ≤ i ∧ i < 288 at range
  have idx : i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact evalAt263 base s pc grant
  · exact evalAt264 base s pc grant
  · exact evalAt265 base s pc grant
  · exact evalAt266 base s pc grant
  · exact evalAt267 base s pc grant
  · exact evalAt268 base s pc grant
  · exact evalAt269 base s pc grant
  · exact evalAt270 base s pc grant
  · exact evalAt271 base s pc grant
  · exact evalAt272 base s pc grant
  · exact evalAt273 base s pc grant
  · exact evalAt274 base s pc grant
  · exact evalAt275 base s pc grant
  · exact evalAt276 base s pc grant
  · exact evalAt277 base s pc grant
  · exact evalAt278 base s pc grant
  · exact evalAt279 base s pc grant
  · exact evalAt280 base s pc grant
  · exact evalAt281 base s pc grant
  · exact evalAt282 base s pc grant
  · exact evalAt283 base s pc grant
  · exact evalAt284 base s pc grant
  · exact evalAt285 base s pc grant
  · exact evalAt286 base s pc grant
  · exact evalAt287 base s pc grant

end Libp2p.CheckEvent.ARM64
