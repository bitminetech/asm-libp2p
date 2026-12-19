import Models.CheckEventRISCV64Entry

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def locate : Gate → Fin 287
  | .g0 => 2
  | .g2 => 5
  | .g4 => 7
  | .g5 => 9
  | .g7 => 11
  | .g9 => 12
  | .g10 => 14
  | .g11 => 16
  | .g13 => 17
  | .g14 => 19
  | .g16 => 20
  | .g17 => 22
  | .g18 => 24
  | .g20 => 25
  | .g21 => 27
  | .g22 => 29
  | .g24 => 34
  | .g26 => 36
  | .g28 => 37
  | .g29 => 39
  | .g30 => 41
  | .g32 => 42
  | .g33 => 44
  | .g34 => 46
  | .g36 => 47
  | .g37 => 49
  | .g38 => 51
  | .g40 => 54
  | .g42 => 57
  | .g43 => 58
  | .g46 => 60
  | .g48 => 61
  | .g49 => 63
  | .g51 => 64
  | .g52 => 66
  | .g53 => 68
  | .g55 => 71
  | .g56 => 73
  | .g59 _ _ => 75
  | .g60 _ _ => 77
  | .g62 _ _ => 80
  | .g63 _ _ => 82
  | .g65 _ _ _ _ => 83
  | .g67 _ _ _ _ => 86
  | .g70 _ _ => 89
  | .g74 => 93
  | .g76 => 94
  | .g77 => 96
  | .g78 => 98
  | .g81 => 101
  | .g83 => 102
  | .g84 => 104
  | .g86 => 105
  | .g87 => 107
  | .g89 => 108
  | .g90 => 110
  | .g92 => 113
  | .g93 => 115
  | .g95 => 117
  | .g97 => 118
  | .g98 => 120
  | .g100 => 123
  | .g101 => 125
  | .g103 => 127
  | .g105 => 128
  | .g106 => 130
  | .g107 => 132
  | .g109 => 135
  | .g110 => 137
  | .g112 => 140
  | .g113 => 142
  | .g115 => 144
  | .g120 => 149
  | .g121 => 150
  | .g123 => 151
  | .g124 => 153
  | .g125 => 155
  | .g127 => 158
  | .g128 => 160
  | .g130 => 161
  | .g131 => 163
  | .g132 => 165
  | .g134 => 168
  | .g135 => 170
  | .g137 => 171
  | .g138 => 173
  | .g139 => 175
  | .g141 => 176
  | .g142 => 178
  | .g143 => 180
  | .g145 => 183
  | .g146 => 185
  | .g148 => 187
  | .g150 => 188
  | .g151 => 190
  | .g152 => 192
  | .g154 => 195
  | .g155 => 196
  | .g158 => 198
  | .g160 => 201
  | .g161 => 203
  | .g163 => 205
  | .g165 => 206
  | .g166 => 208
  | .g168 => 211
  | .g169 => 213
  | .g171 => 215
  | .g173 => 216
  | .g174 => 218
  | .g175 => 220
  | .g177 => 223
  | .g178 => 225
  | .g180 => 227
  | .g185 => 232
  | .g186 => 233
  | .g190 => 237
  | .g191 => 238
  | .g195 => 242
  | .g196 => 243
  | .g198 => 244
  | .g199 => 246
  | .g200 => 248
  | .g202 => 251
  | .g203 => 253
  | .g205 => 256
  | .g206 => 258
  | .g208 => 260
  | .g210 => 261
  | .g211 => 263
  | .g212 => 265
  | .g214 => 267
  | .g215 => 271
  | .g217 => 275
  | .g219 => 277
  | .bad => 278
  | .ok => 280
  | .address => 282

def events (c : Call) : Gate → List Observation
  | .g0 => [event c.base 2 (some (c.a.bound,8)), event c.base 3 none, event c.base 4 none]
  | .g2 => [event c.base 5 (some (c.a.input + word 0,8)), event c.base 6 none]
  | .g4 => [event c.base 7 none, event c.base 8 none]
  | .g5 => [event c.base 9 none, event c.base 10 none]
  | .g7 => [event c.base 11 (some (c.a.input + word 8,8))]
  | .g9 => [event c.base 12 none, event c.base 13 none]
  | .g10 => [event c.base 14 none, event c.base 15 none]
  | .g11 => [event c.base 16 none]
  | .g13 => [event c.base 17 none, event c.base 18 none]
  | .g14 => [event c.base 19 none]
  | .g16 => [event c.base 20 none, event c.base 21 none]
  | .g17 => [event c.base 22 none, event c.base 23 none]
  | .g18 => [event c.base 24 none]
  | .g20 => [event c.base 25 none, event c.base 26 none]
  | .g21 => [event c.base 27 none, event c.base 28 none]
  | .g22 => [event c.base 29 (some (c.a.input + word 24,8)), event c.base 30 none, event c.base 31 none, event c.base 32 none, event c.base 33 none]
  | .g24 => [event c.base 34 none, event c.base 35 none]
  | .g26 => [event c.base 36 none]
  | .g28 => [event c.base 37 none, event c.base 38 none]
  | .g29 => [event c.base 39 none, event c.base 40 none]
  | .g30 => [event c.base 41 none]
  | .g32 => [event c.base 42 none, event c.base 43 none]
  | .g33 => [event c.base 44 none, event c.base 45 none]
  | .g34 => [event c.base 46 none]
  | .g36 => [event c.base 47 none, event c.base 48 none]
  | .g37 => [event c.base 49 none, event c.base 50 none]
  | .g38 => [event c.base 51 (some (c.a.input + word 56,8)), event c.base 52 none, event c.base 53 none]
  | .g40 => [event c.base 54 (some (c.a.input + word 112,8)), event c.base 55 none, event c.base 56 none]
  | .g42 => [event c.base 57 none]
  | .g43 => [event c.base 58 (some (c.a.state + word 1520,8)), event c.base 59 none]
  | .g46 => [event c.base 60 none]
  | .g48 => [event c.base 61 none, event c.base 62 none]
  | .g49 => [event c.base 63 none]
  | .g51 => [event c.base 64 none, event c.base 65 none]
  | .g52 => [event c.base 66 none, event c.base 67 none]
  | .g53 => [event c.base 68 (some (c.a.input + word 32,8)), event c.base 69 none, event c.base 70 none]
  | .g55 => [event c.base 71 none, event c.base 72 none]
  | .g56 => [event c.base 73 none, event c.base 74 none]
  | .g59 _ _ => [event c.base 75 none, event c.base 76 none]
  | .g60 off _ => [event c.base 77 (some (c.a.input + word off,8)), event c.base 78 none, event c.base 79 none]
  | .g62 _ _ => [event c.base 80 none, event c.base 81 none]
  | .g63 _ _ => [event c.base 82 none]
  | .g65 _ _ pos _ => [event c.base 83 (some (c.a.input + word pos,1)), event c.base 84 none, event c.base 85 none]
  | .g67 _ _ _ _ => [event c.base 86 none, event c.base 87 none, event c.base 88 none]
  | .g70 _ _ => [event c.base 89 none, event c.base 90 none, event c.base 91 none, event c.base 92 none]
  | .g74 => [event c.base 93 none]
  | .g76 => [event c.base 94 none, event c.base 95 none]
  | .g77 => [event c.base 96 none, event c.base 97 none]
  | .g78 => [event c.base 98 (some (c.a.input + word 24,8)), event c.base 99 none, event c.base 100 none]
  | .g81 => [event c.base 101 none]
  | .g83 => [event c.base 102 none, event c.base 103 none]
  | .g84 => [event c.base 104 none]
  | .g86 => [event c.base 105 none, event c.base 106 none]
  | .g87 => [event c.base 107 none]
  | .g89 => [event c.base 108 none, event c.base 109 none]
  | .g90 => [event c.base 110 (some (c.a.input + word 16,8)), event c.base 111 none, event c.base 112 none]
  | .g92 => [event c.base 113 none, event c.base 114 none]
  | .g93 => [event c.base 115 none, event c.base 116 none]
  | .g95 => [event c.base 117 none]
  | .g97 => [event c.base 118 none, event c.base 119 none]
  | .g98 => [event c.base 120 (some (c.a.input + word 16,8)), event c.base 121 none, event c.base 122 none]
  | .g100 => [event c.base 123 none, event c.base 124 none]
  | .g101 => [event c.base 125 none, event c.base 126 none]
  | .g103 => [event c.base 127 none]
  | .g105 => [event c.base 128 none, event c.base 129 none]
  | .g106 => [event c.base 130 none, event c.base 131 none]
  | .g107 => [event c.base 132 (some (c.a.input + word 16,8)), event c.base 133 none, event c.base 134 none]
  | .g109 => [event c.base 135 none, event c.base 136 none]
  | .g110 => [event c.base 137 (some (c.a.input + word 56,8)), event c.base 138 none, event c.base 139 none]
  | .g112 => [event c.base 140 none, event c.base 141 none]
  | .g113 => [event c.base 142 none, event c.base 143 none]
  | .g115 => [event c.base 144 none, event c.base 145 none, event c.base 146 (some (c.a.state + word 696,8)), event c.base 147 (some (c.a.input + word 64,8)), event c.base 148 none]
  | .g120 => [event c.base 149 none]
  | .g121 => [event c.base 150 none]
  | .g123 => [event c.base 151 none, event c.base 152 none]
  | .g124 => [event c.base 153 none, event c.base 154 none]
  | .g125 => [event c.base 155 (some (c.a.input + word 24,8)), event c.base 156 none, event c.base 157 none]
  | .g127 => [event c.base 158 none, event c.base 159 none]
  | .g128 => [event c.base 160 none]
  | .g130 => [event c.base 161 none, event c.base 162 none]
  | .g131 => [event c.base 163 none, event c.base 164 none]
  | .g132 => [event c.base 165 (some (c.a.input + word 24,8)), event c.base 166 none, event c.base 167 none]
  | .g134 => [event c.base 168 none, event c.base 169 none]
  | .g135 => [event c.base 170 none]
  | .g137 => [event c.base 171 none, event c.base 172 none]
  | .g138 => [event c.base 173 none, event c.base 174 none]
  | .g139 => [event c.base 175 none]
  | .g141 => [event c.base 176 none, event c.base 177 none]
  | .g142 => [event c.base 178 none, event c.base 179 none]
  | .g143 => [event c.base 180 (some (c.a.input + word 16,8)), event c.base 181 none, event c.base 182 none]
  | .g145 => [event c.base 183 none, event c.base 184 none]
  | .g146 => [event c.base 185 none, event c.base 186 none]
  | .g148 => [event c.base 187 none]
  | .g150 => [event c.base 188 none, event c.base 189 none]
  | .g151 => [event c.base 190 none, event c.base 191 none]
  | .g152 => [event c.base 192 (some (c.a.input + word 16,8)), event c.base 193 none, event c.base 194 none]
  | .g154 => [event c.base 195 none]
  | .g155 => [event c.base 196 (some (c.a.state + word 1216,8)), event c.base 197 none]
  | .g158 => [event c.base 198 (some (c.a.input + word 24,8)), event c.base 199 none, event c.base 200 none]
  | .g160 => [event c.base 201 none, event c.base 202 none]
  | .g161 => [event c.base 203 none, event c.base 204 none]
  | .g163 => [event c.base 205 none]
  | .g165 => [event c.base 206 none, event c.base 207 none]
  | .g166 => [event c.base 208 (some (c.a.input + word 16,8)), event c.base 209 none, event c.base 210 none]
  | .g168 => [event c.base 211 none, event c.base 212 none]
  | .g169 => [event c.base 213 none, event c.base 214 none]
  | .g171 => [event c.base 215 none]
  | .g173 => [event c.base 216 none, event c.base 217 none]
  | .g174 => [event c.base 218 none, event c.base 219 none]
  | .g175 => [event c.base 220 (some (c.a.input + word 24,8)), event c.base 221 none, event c.base 222 none]
  | .g177 => [event c.base 223 none, event c.base 224 none]
  | .g178 => [event c.base 225 none, event c.base 226 none]
  | .g180 => [event c.base 227 (some (c.a.state + word 688,8)), event c.base 228 none, event c.base 229 none, event c.base 230 (some (c.a.input + word 32,8)), event c.base 231 none]
  | .g185 => [event c.base 232 none]
  | .g186 => [event c.base 233 none, event c.base 234 none, event c.base 235 (some (c.a.input + word 40,8)), event c.base 236 none]
  | .g190 => [event c.base 237 none]
  | .g191 => [event c.base 238 none, event c.base 239 none, event c.base 240 (some (c.a.input + word 48,8)), event c.base 241 none]
  | .g195 => [event c.base 242 none]
  | .g196 => [event c.base 243 none]
  | .g198 => [event c.base 244 none, event c.base 245 none]
  | .g199 => [event c.base 246 none, event c.base 247 none]
  | .g200 => [event c.base 248 (some (c.a.input + word 24,8)), event c.base 249 none, event c.base 250 none]
  | .g202 => [event c.base 251 none, event c.base 252 none]
  | .g203 => [event c.base 253 (some (c.a.input + word 32,8)), event c.base 254 none, event c.base 255 none]
  | .g205 => [event c.base 256 none, event c.base 257 none]
  | .g206 => [event c.base 258 none, event c.base 259 none]
  | .g208 => [event c.base 260 none]
  | .g210 => [event c.base 261 none, event c.base 262 none]
  | .g211 => [event c.base 263 none, event c.base 264 none]
  | .g212 => [event c.base 265 (some (c.a.state + word 1520,8)), event c.base 266 none]
  | .g214 => [event c.base 267 none, event c.base 268 none, event c.base 269 none, event c.base 270 none]
  | .g215 => [event c.base 271 (some (c.a.input + word 56,8)), event c.base 272 none, event c.base 273 none, event c.base 274 none]
  | .g217 => [event c.base 275 none, event c.base 276 none]
  | .g219 => [event c.base 277 none]
  | _ => []

def registers (c : Call) (t : Machine) : Gate → Prop
  | .g0 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x11 = some (c.a.bound) ∧ t.regs.get? .x12 = some (c.a.state)
  | .g2 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.extent)
  | .g4 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g5 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g7 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g9 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g10 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g11 => t.regs.get? .x10 = some (c.a.input)
  | .g13 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g14 => True
  | .g16 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g17 => t.regs.get? .x13 = some (c.a.q.event 0)
  | .g18 => True
  | .g20 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g21 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g22 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g24 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)
  | .g26 => True
  | .g28 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g29 => t.regs.get? .x13 = some (c.a.q.event 0)
  | .g30 => True
  | .g32 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g33 => t.regs.get? .x13 = some (c.a.q.event 0)
  | .g34 => True
  | .g36 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g37 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g38 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state)
  | .g40 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state)
  | .g42 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 112)
  | .g43 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state)
  | .g46 => t.regs.get? .x10 = some (c.a.input)
  | .g48 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g49 => True
  | .g51 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g52 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g53 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g55 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)
  | .g56 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)
  | .g59 off n => t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))
  | .g60 off n => t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))
  | .g62 off n => t.regs.get? .x14 = some (c.a.q.event off) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))
  | .g63 off n => t.regs.get? .x14 = some (c.a.q.event off) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))
  | .g65 off n pos len => t.regs.get? .x11 = some ((c.a.input + word pos)) ∧ t.regs.get? .x14 = some (word len) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))
  | .g67 off n pos len => t.regs.get? .x11 = some ((c.a.input + word pos)) ∧ t.regs.get? .x14 = some (word len) ∧ t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))
  | .g70 off n => t.regs.get? .x15 = some (word n) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - word off)) ∧ t.regs.get? .x17 = some ((c.a.input + word off))
  | .g74 => True
  | .g76 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g77 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g78 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g81 => True
  | .g83 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g84 => True
  | .g86 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g87 => True
  | .g89 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g90 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g92 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g93 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g95 => True
  | .g97 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g98 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g100 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g101 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g103 => True
  | .g105 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g106 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g107 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g109 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g110 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g112 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56)
  | .g113 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56)
  | .g115 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 56) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - 72#64))
  | .g120 => t.regs.get? .x15 = some (c.a.q.event 64) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 72#64) - c.a.q.event 56) &&& 0xfffffffffffffff8#64))
  | .g121 => True
  | .g123 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g124 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g125 => t.regs.get? .x10 = some (c.a.input)
  | .g127 => t.regs.get? .x15 = some (c.a.q.event 24)
  | .g128 => True
  | .g130 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g131 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g132 => t.regs.get? .x10 = some (c.a.input)
  | .g134 => t.regs.get? .x15 = some (c.a.q.event 24)
  | .g135 => True
  | .g137 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g138 => t.regs.get? .x13 = some (c.a.q.event 0)
  | .g139 => True
  | .g141 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g142 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g143 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g145 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g146 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g148 => True
  | .g150 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g151 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g152 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g154 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g155 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g158 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g160 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)
  | .g161 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)
  | .g163 => True
  | .g165 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g166 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g168 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g169 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 16)
  | .g171 => True
  | .g173 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g174 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g175 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g177 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)
  | .g178 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)
  | .g180 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x15 = some (c.a.q.event 24) ∧ t.regs.get? .x16 = some ((c.a.q.event 0 - 56#64))
  | .g185 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 32) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)
  | .g186 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 32) ∧ t.regs.get? .x16 = some ((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)
  | .g190 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 40) ∧ t.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)
  | .g191 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x15 = some (c.a.q.event 40) ∧ t.regs.get? .x16 = some ((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64)) ∧ t.regs.get? .x17 = some (c.a.q.state 688)
  | .g195 => t.regs.get? .x15 = some (c.a.q.event 48) ∧ t.regs.get? .x16 = some ((((((((c.a.q.event 0 - 56#64) - c.a.q.event 24) &&& 0xfffffffffffffff8#64) - c.a.q.event 32) &&& 0xfffffffffffffff8#64) - c.a.q.event 40) &&& 0xfffffffffffffff8#64))
  | .g196 => True
  | .g198 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g199 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g200 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g202 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 24)
  | .g203 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g205 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)
  | .g206 => t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 32)
  | .g208 => True
  | .g210 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x14 = some (c.a.q.event 8)
  | .g211 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g212 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x12 = some (c.a.state) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g214 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g215 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0)
  | .g217 => t.regs.get? .x10 = some (c.a.input) ∧ t.regs.get? .x13 = some (c.a.q.event 0) ∧ t.regs.get? .x15 = some (c.a.q.event 56)
  | .g219 => t.regs.get? .x10 = some (c.a.input)
  | .bad => True
  | .ok => True
  | .address => t.regs.get? .x10 = some (c.a.input)

structure Fixed (c : Call) (p : Mapping) (s x t : Machine) : Prop where
  stable : Stable p s t
  stack : t.regs.get? .x2 = some c.frame
  memory : t.mem = x.mem
  loaded : ImageMapped (p.view t) c.base
  inputs : Inputs c.a (loadWord p t) (p.view t).byteAt
  same : Same c p s t

structure AtGate (c : Call) (p : Mapping) (s x t : Machine) (g : Gate) : Prop where
  fixed : Fixed c p s x t
  pc : t.regs.get? .PC = some (sitePC c.base (locate g))
  values : registers c t g

end Libp2p.CheckEvent.RISCV64
