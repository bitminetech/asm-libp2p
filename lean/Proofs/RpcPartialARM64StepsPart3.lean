import Proofs.RpcPartialARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt108 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 108)) (_grant : allowed s 108) :
    (program base).evalInst (instructions[108]'(by decide)) s = scalar base s 108 := by
  have op : instructions[108]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 192 false := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt109 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 109)) (_grant : allowed s 109) :
    (program base).evalInst (instructions[109]'(by decide)) s = scalar base s 109 := by
  have op : instructions[109]'(by decide) = .addSubImm .W64 .ADD .x2 .sp 200 false := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt110 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 110)) (_grant : allowed s 110) :
    (program base).evalInst (instructions[110]'(by decide)) s = scalar base s 110 := by
  have op : instructions[110]'(by decide) = .bl (-114760) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt111 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 111)) (_grant : allowed s 111) :
    (program base).evalInst (instructions[111]'(by decide)) s = scalar base s 111 := by
  have op : instructions[111]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt112 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 112)) (_grant : allowed s 112) :
    (program base).evalInst (instructions[112]'(by decide)) s = scalar base s 112 := by
  have op : instructions[112]'(by decide) = .addSubImm .W64 .ADD .x1 .sp 192 false := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt113 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 113)) (_grant : allowed s 113) :
    (program base).evalInst (instructions[113]'(by decide)) s = scalar base s 113 := by
  have op : instructions[113]'(by decide) = .addSubImm .W64 .ADD .x2 .sp 464 false := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt114 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 114)) (_grant : allowed s 114) :
    (program base).evalInst (instructions[114]'(by decide)) s = scalar base s 114 := by
  have op : instructions[114]'(by decide) = .bl (-68152) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt115 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 115)) (_grant : allowed s 115) :
    (program base).evalInst (instructions[115]'(by decide)) s = scalar base s 115 := by
  have op : instructions[115]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .sp 464) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt116 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 116)) (_grant : allowed s 116) :
    (program base).evalInst (instructions[116]'(by decide)) s = scalar base s 116 := by
  have op : instructions[116]'(by decide) = .addSubImm .W64 .ADDS .xzr .x4 1 false := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt117 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 117)) (_grant : allowed s 117) :
    (program base).evalInst (instructions[117]'(by decide)) s = scalar base s 117 := by
  have op : instructions[117]'(by decide) = .bCond .EQ (96) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt118 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 118)) (_grant : allowed s 118) :
    (program base).evalInst (instructions[118]'(by decide)) s = scalar base s 118 := by
  have op : instructions[118]'(by decide) = .ldr .W64 .X64 false .x0 (.Offset .sp 16) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt119 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 119)) (_grant : allowed s 119) :
    (program base).evalInst (instructions[119]'(by decide)) s = scalar base s 119 := by
  have op : instructions[119]'(by decide) = .ldr .W64 .X64 false .x1 (.Offset .sp 24) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt120 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 120)) (_grant : allowed s 120) :
    (program base).evalInst (instructions[120]'(by decide)) s = scalar base s 120 := by
  have op : instructions[120]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x1 0) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt121 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 121)) (_grant : allowed s 121) :
    (program base).evalInst (instructions[121]'(by decide)) s = scalar base s 121 := by
  have op : instructions[121]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x0 1352) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt122 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 122)) (_grant : allowed s 122) :
    (program base).evalInst (instructions[122]'(by decide)) s = scalar base s 122 := by
  have op : instructions[122]'(by decide) = .dataProc3 .W64 .MADD .x5 .x5 .x6 .xzr := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt123 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 123)) (_grant : allowed s 123) :
    (program base).evalInst (instructions[123]'(by decide)) s = scalar base s 123 := by
  have op : instructions[123]'(by decide) = .addSubShift .W64 .ADD .x5 .x5 .x4 .LSL 0 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt124 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 124)) (_grant : allowed s 124) :
    (program base).evalInst (instructions[124]'(by decide)) s = scalar base s 124 := by
  have op : instructions[124]'(by decide) = .bitfield .W64 .UBFM .x5 .x5 58 57 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt125 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 125)) (_grant : allowed s 125) :
    (program base).evalInst (instructions[125]'(by decide)) s = scalar base s 125 := by
  have op : instructions[125]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x0 1360) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt126 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 126)) (_grant : allowed s 126) :
    (program base).evalInst (instructions[126]'(by decide)) s = scalar base s 126 := by
  have op : instructions[126]'(by decide) = .addSubShift .W64 .ADD .x5 .x5 .x6 .LSL 0 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt127 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 127)) (_grant : allowed s 127) :
    (program base).evalInst (instructions[127]'(by decide)) s = scalar base s 127 := by
  have op : instructions[127]'(by decide) = .addSubShift .W64 .ADD .x5 .x5 .x0 .LSL 0 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt128 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 128)) (_grant : allowed s 128) :
    (program base).evalInst (instructions[128]'(by decide)) s = scalar base s 128 := by
  have op : instructions[128]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x5 0) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt129 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 129)) (_grant : allowed s 129) :
    (program base).evalInst (instructions[129]'(by decide)) s = scalar base s 129 := by
  have op : instructions[129]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 3 63 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt130 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 130)) (_grant : allowed s 130) :
    (program base).evalInst (instructions[130]'(by decide)) s = scalar base s 130 := by
  have op : instructions[130]'(by decide) = .logicalImm .W64 .AND .x6 .x6 3 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt131 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 131)) (_grant : allowed s 131) :
    (program base).evalInst (instructions[131]'(by decide)) s = scalar base s 131 := by
  have op : instructions[131]'(by decide) = .str .W64 .x6 (.Offset .sp 136) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt132 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 132)) (_grant : allowed s 132) :
    (program base).evalInst (instructions[132]'(by decide)) s = scalar base s 132 := by
  have op : instructions[132]'(by decide) = .moveWide .W64 .MOVZ .x7 456 0 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt133 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 133)) (_grant : allowed s 133) :
    (program base).evalInst (instructions[133]'(by decide)) s = scalar base s 133 := by
  have op : instructions[133]'(by decide) = .dataProc3 .W64 .MADD .x4 .x4 .x7 .xzr := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt134 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 134)) (_grant : allowed s 134) :
    (program base).evalInst (instructions[134]'(by decide)) s = scalar base s 134 := by
  have op : instructions[134]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x0 1344) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt135 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 135)) (_grant : allowed s 135) :
    (program base).evalInst (instructions[135]'(by decide)) s = scalar base s 135 := by
  have op : instructions[135]'(by decide) = .addSubShift .W64 .ADD .x4 .x4 .x5 .LSL 0 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt136 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 136)) (_grant : allowed s 136) :
    (program base).evalInst (instructions[136]'(by decide)) s = scalar base s 136 := by
  have op : instructions[136]'(by decide) = .addSubShift .W64 .ADD .x4 .x4 .x0 .LSL 0 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt137 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 137)) (_grant : allowed s 137) :
    (program base).evalInst (instructions[137]'(by decide)) s = scalar base s 137 := by
  have op : instructions[137]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x4 8) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt138 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 138)) (_grant : allowed s 138) :
    (program base).evalInst (instructions[138]'(by decide)) s = scalar base s 138 := by
  have op : instructions[138]'(by decide) = .logicalImm .W64 .AND .x5 .x5 4 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt139 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 139)) (_grant : allowed s 139) :
    (program base).evalInst (instructions[139]'(by decide)) s = scalar base s 139 := by
  have op : instructions[139]'(by decide) = .addSubImm .W64 .SUBS .xzr .x5 0 false := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt140 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 140)) (_grant : allowed s 140) :
    (program base).evalInst (instructions[140]'(by decide)) s = scalar base s 140 := by
  have op : instructions[140]'(by decide) = .bCond .NE (12) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt141 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 141)) (_grant : allowed s 141) :
    (program base).evalInst (instructions[141]'(by decide)) s = scalar base s 141 := by
  have op : instructions[141]'(by decide) = .moveWide .W64 .MOVZ .x6 0 0 := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt142 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 142)) (_grant : allowed s 142) :
    (program base).evalInst (instructions[142]'(by decide)) s = scalar base s 142 := by
  have op : instructions[142]'(by decide) = .str .W64 .x6 (.Offset .sp 96) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

private theorem evalAt143 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 143)) (_grant : allowed s 143) :
    (program base).evalInst (instructions[143]'(by decide)) s = scalar base s 143 := by
  have op : instructions[143]'(by decide) = .ldr .W64 .X64 false .x4 (.Offset .sp 112) := rfl
  rw [op]
  check_rpc_partial_scalar _pc _grant s

theorem evalScalar3 (base : Word) (s : State) (i : Fin 206)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 108 ≤ i.val ∧ i.val < 144) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 206 at hi
  change 108 ≤ i ∧ i < 144 at range
  have idx : i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact evalAt139 base s pc grant
  · exact evalAt140 base s pc grant
  · exact evalAt141 base s pc grant
  · exact evalAt142 base s pc grant
  · exact evalAt143 base s pc grant

end Libp2p.RpcPartial.ARM64
