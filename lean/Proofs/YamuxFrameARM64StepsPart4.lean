import Proofs.YamuxFrameARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt144 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 144)) (_grant : allowed s 144) :
    (program base).evalInst (instructions[144]'(by decide)) s = scalar base s 144 := by
  have op : instructions[144]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x4 1528) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt145 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 145)) (_grant : allowed s 145) :
    (program base).evalInst (instructions[145]'(by decide)) s = scalar base s 145 := by
  have op : instructions[145]'(by decide) = .str .W64 .x6 (.Offset .sp 176) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt146 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 146)) (_grant : allowed s 146) :
    (program base).evalInst (instructions[146]'(by decide)) s = scalar base s 146 := by
  have op : instructions[146]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x4 1544) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt147 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 147)) (_grant : allowed s 147) :
    (program base).evalInst (instructions[147]'(by decide)) s = scalar base s 147 := by
  have op : instructions[147]'(by decide) = .str .W64 .x6 (.Offset .sp 184) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt148 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 148)) (_grant : allowed s 148) :
    (program base).evalInst (instructions[148]'(by decide)) s = scalar base s 148 := by
  have op : instructions[148]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x3 24) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt149 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 149)) (_grant : allowed s 149) :
    (program base).evalInst (instructions[149]'(by decide)) s = scalar base s 149 := by
  have op : instructions[149]'(by decide) = .str .W64 .x6 (.Offset .sp 128) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt150 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 150)) (_grant : allowed s 150) :
    (program base).evalInst (instructions[150]'(by decide)) s = scalar base s 150 := by
  have op : instructions[150]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x3 96) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt151 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 151)) (_grant : allowed s 151) :
    (program base).evalInst (instructions[151]'(by decide)) s = scalar base s 151 := by
  have op : instructions[151]'(by decide) = .str .W64 .x6 (.Offset .sp 136) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt152 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 152)) (_grant : allowed s 152) :
    (program base).evalInst (instructions[152]'(by decide)) s = scalar base s 152 := by
  have op : instructions[152]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x3 104) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt153 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 153)) (_grant : allowed s 153) :
    (program base).evalInst (instructions[153]'(by decide)) s = scalar base s 153 := by
  have op : instructions[153]'(by decide) = .str .W64 .x6 (.Offset .sp 144) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt154 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 154)) (_grant : allowed s 154) :
    (program base).evalInst (instructions[154]'(by decide)) s = scalar base s 154 := by
  have op : instructions[154]'(by decide) = .ldr .W64 .X64 false .x6 (.Offset .x3 0) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt155 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 155)) (_grant : allowed s 155) :
    (program base).evalInst (instructions[155]'(by decide)) s = scalar base s 155 := by
  have op : instructions[155]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 32 31 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt156 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 156)) (_grant : allowed s 156) :
    (program base).evalInst (instructions[156]'(by decide)) s = scalar base s 156 := by
  have op : instructions[156]'(by decide) = .bitfield .W64 .UBFM .x6 .x6 32 63 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt157 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 157)) (_grant : allowed s 157) :
    (program base).evalInst (instructions[157]'(by decide)) s = scalar base s 157 := by
  have op : instructions[157]'(by decide) = .str .W64 .x6 (.Offset .sp 152) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt158 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 158)) (_grant : allowed s 158) :
    (program base).evalInst (instructions[158]'(by decide)) s = scalar base s 158 := by
  have op : instructions[158]'(by decide) = .moveWide .W64 .MOVN .x6 0 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt159 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 159)) (_grant : allowed s 159) :
    (program base).evalInst (instructions[159]'(by decide)) s = scalar base s 159 := by
  have op : instructions[159]'(by decide) = .str .W64 .x6 (.Offset .sp 192) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt160 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 160)) (_grant : allowed s 160) :
    (program base).evalInst (instructions[160]'(by decide)) s = scalar base s 160 := by
  have op : instructions[160]'(by decide) = .ldr .W64 .X64 false .x7 (.Offset .x3 120) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt161 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 161)) (_grant : allowed s 161) :
    (program base).evalInst (instructions[161]'(by decide)) s = scalar base s 161 := by
  have op : instructions[161]'(by decide) = .str .W64 .x7 (.Offset .sp 168) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt162 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 162)) (_grant : allowed s 162) :
    (program base).evalInst (instructions[162]'(by decide)) s = scalar base s 162 := by
  have op : instructions[162]'(by decide) = .ldr .W64 .X64 false .x5 (.Offset .x0 1312) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt163 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 163)) (_grant : allowed s 163) :
    (program base).evalInst (instructions[163]'(by decide)) s = scalar base s 163 := by
  have op : instructions[163]'(by decide) = .addSubImm .W64 .ADDS .xzr .x7 1 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt164 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 164)) (_grant : allowed s 164) :
    (program base).evalInst (instructions[164]'(by decide)) s = scalar base s 164 := by
  have op : instructions[164]'(by decide) = .bCond .EQ (24) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt165 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 165)) (_grant : allowed s 165) :
    (program base).evalInst (instructions[165]'(by decide)) s = scalar base s 165 := by
  have op : instructions[165]'(by decide) = .moveWide .W64 .MOVZ .x6 368 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt166 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 166)) (_grant : allowed s 166) :
    (program base).evalInst (instructions[166]'(by decide)) s = scalar base s 166 := by
  have op : instructions[166]'(by decide) = .dataProc3 .W64 .MADD .x7 .x7 .x6 .xzr := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt167 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 167)) (_grant : allowed s 167) :
    (program base).evalInst (instructions[167]'(by decide)) s = scalar base s 167 := by
  have op : instructions[167]'(by decide) = .addSubShift .W64 .ADD .x7 .x7 .x5 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt168 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 168)) (_grant : allowed s 168) :
    (program base).evalInst (instructions[168]'(by decide)) s = scalar base s 168 := by
  have op : instructions[168]'(by decide) = .addSubImm .W64 .ADD .x7 .x7 112 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt169 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 169)) (_grant : allowed s 169) :
    (program base).evalInst (instructions[169]'(by decide)) s = scalar base s 169 := by
  have op : instructions[169]'(by decide) = .str .W64 .x7 (.Offset .sp 104) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt170 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 170)) (_grant : allowed s 170) :
    (program base).evalInst (instructions[170]'(by decide)) s = scalar base s 170 := by
  have op : instructions[170]'(by decide) = .ldr .W64 .X64 false .x7 (.Offset .x3 112) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt171 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 171)) (_grant : allowed s 171) :
    (program base).evalInst (instructions[171]'(by decide)) s = scalar base s 171 := by
  have op : instructions[171]'(by decide) = .str .W64 .x7 (.Offset .sp 160) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt172 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 172)) (_grant : allowed s 172) :
    (program base).evalInst (instructions[172]'(by decide)) s = scalar base s 172 := by
  have op : instructions[172]'(by decide) = .moveWide .W64 .MOVZ .x6 0 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt173 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 173)) (_grant : allowed s 173) :
    (program base).evalInst (instructions[173]'(by decide)) s = scalar base s 173 := by
  have op : instructions[173]'(by decide) = .str .W64 .x6 (.Offset .sp 112) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt174 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 174)) (_grant : allowed s 174) :
    (program base).evalInst (instructions[174]'(by decide)) s = scalar base s 174 := by
  have op : instructions[174]'(by decide) = .addSubImm .W64 .ADDS .xzr .x7 1 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt175 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 175)) (_grant : allowed s 175) :
    (program base).evalInst (instructions[175]'(by decide)) s = scalar base s 175 := by
  have op : instructions[175]'(by decide) = .bCond .EQ (24) := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt176 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 176)) (_grant : allowed s 176) :
    (program base).evalInst (instructions[176]'(by decide)) s = scalar base s 176 := by
  have op : instructions[176]'(by decide) = .moveWide .W64 .MOVZ .x6 368 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt177 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 177)) (_grant : allowed s 177) :
    (program base).evalInst (instructions[177]'(by decide)) s = scalar base s 177 := by
  have op : instructions[177]'(by decide) = .dataProc3 .W64 .MADD .x7 .x7 .x6 .xzr := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt178 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 178)) (_grant : allowed s 178) :
    (program base).evalInst (instructions[178]'(by decide)) s = scalar base s 178 := by
  have op : instructions[178]'(by decide) = .addSubShift .W64 .ADD .x7 .x7 .x5 .LSL 0 := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

private theorem evalAt179 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 179)) (_grant : allowed s 179) :
    (program base).evalInst (instructions[179]'(by decide)) s = scalar base s 179 := by
  have op : instructions[179]'(by decide) = .addSubImm .W64 .ADD .x7 .x7 120 false := rfl
  rw [op]
  check_yamux_frame_scalar _pc _grant s

theorem evalScalar4 (base : Word) (s : State) (i : Fin 263)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 144 ≤ i.val ∧ i.val < 180) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 263 at hi
  change 144 ≤ i ∧ i < 180 at range
  have idx : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalAt144 base s pc grant
  · exact evalAt145 base s pc grant
  · exact evalAt146 base s pc grant
  · exact evalAt147 base s pc grant
  · exact evalAt148 base s pc grant
  · exact evalAt149 base s pc grant
  · exact evalAt150 base s pc grant
  · exact evalAt151 base s pc grant
  · exact evalAt152 base s pc grant
  · exact evalAt153 base s pc grant
  · exact evalAt154 base s pc grant
  · exact evalAt155 base s pc grant
  · exact evalAt156 base s pc grant
  · exact evalAt157 base s pc grant
  · exact evalAt158 base s pc grant
  · exact evalAt159 base s pc grant
  · exact evalAt160 base s pc grant
  · exact evalAt161 base s pc grant
  · exact evalAt162 base s pc grant
  · exact evalAt163 base s pc grant
  · exact evalAt164 base s pc grant
  · exact evalAt165 base s pc grant
  · exact evalAt166 base s pc grant
  · exact evalAt167 base s pc grant
  · exact evalAt168 base s pc grant
  · exact evalAt169 base s pc grant
  · exact evalAt170 base s pc grant
  · exact evalAt171 base s pc grant
  · exact evalAt172 base s pc grant
  · exact evalAt173 base s pc grant
  · exact evalAt174 base s pc grant
  · exact evalAt175 base s pc grant
  · exact evalAt176 base s pc grant
  · exact evalAt177 base s pc grant
  · exact evalAt178 base s pc grant
  · exact evalAt179 base s pc grant

end Libp2p.YamuxFrame.ARM64
