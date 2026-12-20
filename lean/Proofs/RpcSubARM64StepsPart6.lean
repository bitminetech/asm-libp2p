import Proofs.RpcSubARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcSub.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt216 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 216)) (_grant : allowed s 216) :
    (program base).evalInst (instructions[216]'(by decide)) s = scalar base s 216 := by
  have op : instructions[216]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 96) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt217 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 217)) (_grant : allowed s 217) :
    (program base).evalInst (instructions[217]'(by decide)) s = scalar base s 217 := by
  have op : instructions[217]'(by decide) = .ldr .W64 .X64 false .x1 (.Offset .sp 104) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt218 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 218)) (_grant : allowed s 218) :
    (program base).evalInst (instructions[218]'(by decide)) s = scalar base s 218 := by
  have op : instructions[218]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .x0 0) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt219 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 219)) (_grant : allowed s 219) :
    (program base).evalInst (instructions[219]'(by decide)) s = scalar base s 219 := by
  have op : instructions[219]'(by decide) = .logicalShift .W64 .ORR .x5 .xzr .x4 .LSL 0 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt220 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 220)) (_grant : allowed s 220) :
    (program base).evalInst (instructions[220]'(by decide)) s = scalar base s 220 := by
  have op : instructions[220]'(by decide) = .bitfield .W64 .UBFM .x5 .x5 2 63 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt221 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 221)) (_grant : allowed s 221) :
    (program base).evalInst (instructions[221]'(by decide)) s = scalar base s 221 := by
  have op : instructions[221]'(by decide) = .logicalImm .W64 .AND .x5 .x5 1 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt222 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 222)) (_grant : allowed s 222) :
    (program base).evalInst (instructions[222]'(by decide)) s = scalar base s 222 := by
  have op : instructions[222]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x1 296) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt223 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 223)) (_grant : allowed s 223) :
    (program base).evalInst (instructions[223]'(by decide)) s = scalar base s 223 := by
  have op : instructions[223]'(by decide) = .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt224 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 224)) (_grant : allowed s 224) :
    (program base).evalInst (instructions[224]'(by decide)) s = scalar base s 224 := by
  have op : instructions[224]'(by decide) = .str .W64 .x6 (.Offset .x1 296) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt225 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 225)) (_grant : allowed s 225) :
    (program base).evalInst (instructions[225]'(by decide)) s = scalar base s 225 := by
  have op : instructions[225]'(by decide) = .logicalImm .W64 .AND .x4 .x4 18446744073709551584 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt226 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 226)) (_grant : allowed s 226) :
    (program base).evalInst (instructions[226]'(by decide)) s = scalar base s 226 := by
  have op : instructions[226]'(by decide) = .str .W64 .x4 (.Offset .x0 0) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt227 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 227)) (_grant : allowed s 227) :
    (program base).evalInst (instructions[227]'(by decide)) s = scalar base s 227 := by
  have op : instructions[227]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x1 312) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt228 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 228)) (_grant : allowed s 228) :
    (program base).evalInst (instructions[228]'(by decide)) s = scalar base s 228 := by
  have op : instructions[228]'(by decide) = .addSubImm .W64 .SUB .x5 .x5 1 false := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt229 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 229)) (_grant : allowed s 229) :
    (program base).evalInst (instructions[229]'(by decide)) s = scalar base s 229 := by
  have op : instructions[229]'(by decide) = .str .W64 .x5 (.Offset .x1 312) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt230 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 230)) (_grant : allowed s 230) :
    (program base).evalInst (instructions[230]'(by decide)) s = scalar base s 230 := by
  have op : instructions[230]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .x1 8) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt231 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 231)) (_grant : allowed s 231) :
    (program base).evalInst (instructions[231]'(by decide)) s = scalar base s 231 := by
  have op : instructions[231]'(by decide) = .ldr .W64 .X64 false .x7 (.Offset .x1 288) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt232 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 232)) (_grant : allowed s 232) :
    (program base).evalInst (instructions[232]'(by decide)) s = scalar base s 232 := by
  have op : instructions[232]'(by decide) = .logicalShift .W64 .ORR .x4 .x4 .x7 .LSL 0 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt233 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 233)) (_grant : allowed s 233) :
    (program base).evalInst (instructions[233]'(by decide)) s = scalar base s 233 := by
  have op : instructions[233]'(by decide) = .logicalShift .W64 .ORR .x4 .x4 .x6 .LSL 0 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt234 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 234)) (_grant : allowed s 234) :
    (program base).evalInst (instructions[234]'(by decide)) s = scalar base s 234 := by
  have op : instructions[234]'(by decide) = .logicalShift .W64 .ORR .x4 .x4 .x5 .LSL 0 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt235 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 235)) (_grant : allowed s 235) :
    (program base).evalInst (instructions[235]'(by decide)) s = scalar base s 235 := by
  have op : instructions[235]'(by decide) = .addSubImm .W64 .SUBS .xzr .x4 0 false := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt236 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 236)) (_grant : allowed s 236) :
    (program base).evalInst (instructions[236]'(by decide)) s = scalar base s 236 := by
  have op : instructions[236]'(by decide) = .bCond .NE (8) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt237 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 237)) (_grant : allowed s 237) :
    (program base).evalInst (instructions[237]'(by decide)) s = scalar base s 237 := by
  have op : instructions[237]'(by decide) = .str .W64 .x4 (.Offset .x1 0) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt238 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 238)) (_grant : allowed s 238) :
    (program base).evalInst (instructions[238]'(by decide)) s = scalar base s 238 := by
  have op : instructions[238]'(by decide) = .moveWide .W64 .MOVZ .x0 0 0 := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt239 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 239)) (_grant : allowed s 239) :
    (program base).evalInst (instructions[239]'(by decide)) s = scalar base s 239 := by
  have op : instructions[239]'(by decide) = .addSubImm .W64 .ADD .sp .sp 624 false := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt240 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 240)) (_grant : allowed s 240) :
    (program base).evalInst (instructions[240]'(by decide)) s = scalar base s 240 := by
  have op : instructions[240]'(by decide) = .ldp .W64 false .x29 .lr (.PostIndex .sp 16) := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

private theorem evalAt241 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 241)) (_grant : allowed s 241) :
    (program base).evalInst (instructions[241]'(by decide)) s = scalar base s 241 := by
  have op : instructions[241]'(by decide) = .ret .lr := rfl
  rw [op]
  check_rpc_sub_scalar _pc _grant s

theorem evalScalar6 (base : Word) (s : State) (i : Fin 242)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 216 ≤ i.val ∧ i.val < 242) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 242 at hi
  change 216 ≤ i ∧ i < 242 at range
  have idx : i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 ∨ i = 240 ∨ i = 241 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt216 base s pc grant
  · exact evalAt217 base s pc grant
  · exact evalAt218 base s pc grant
  · exact evalAt219 base s pc grant
  · exact evalAt220 base s pc grant
  · exact evalAt221 base s pc grant
  · exact evalAt222 base s pc grant
  · exact evalAt223 base s pc grant
  · exact evalAt224 base s pc grant
  · exact evalAt225 base s pc grant
  · exact evalAt226 base s pc grant
  · exact evalAt227 base s pc grant
  · exact evalAt228 base s pc grant
  · exact evalAt229 base s pc grant
  · exact evalAt230 base s pc grant
  · exact evalAt231 base s pc grant
  · exact evalAt232 base s pc grant
  · exact evalAt233 base s pc grant
  · exact evalAt234 base s pc grant
  · exact evalAt235 base s pc grant
  · exact evalAt236 base s pc grant
  · exact evalAt237 base s pc grant
  · exact evalAt238 base s pc grant
  · exact evalAt239 base s pc grant
  · exact evalAt240 base s pc grant
  · exact evalAt241 base s pc grant

end Libp2p.RpcSub.ARM64
