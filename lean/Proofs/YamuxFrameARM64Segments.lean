import Proofs.YamuxFrameARM64SegmentsPart7
import Proofs.YamuxFrameARM64SegmentsPart6
import Proofs.YamuxFrameARM64SegmentsPart5
import Proofs.YamuxFrameARM64SegmentsPart4
import Proofs.YamuxFrameARM64SegmentsPart3
import Proofs.YamuxFrameARM64SegmentsPart2
import Proofs.YamuxFrameARM64SegmentsPart1
import Proofs.YamuxFrameARM64SegmentsPart0
import Proofs.YamuxFrameARM64Steps
import Models.YamuxFrameARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 100000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 263) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 263) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 263) → Prop
  | [] => True
  | i::rest => s.pc = address b (4 * i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 263) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  by_cases h0 : i.val < 36
  · exact allowed.grantAt0 s i h (by omega)
  by_cases h1 : i.val < 72
  · exact allowed.grantAt1 s i h (by omega)
  by_cases h2 : i.val < 108
  · exact allowed.grantAt2 s i h (by omega)
  by_cases h3 : i.val < 144
  · exact allowed.grantAt3 s i h (by omega)
  by_cases h4 : i.val < 180
  · exact allowed.grantAt4 s i h (by omega)
  by_cases h5 : i.val < 216
  · exact allowed.grantAt5 s i h (by omega)
  by_cases h6 : i.val < 252
  · exact allowed.grantAt6 s i h (by omega)
  have bound : i.val < 263 := i.isLt
  exact allowed.grantAt7 s i h (by omega)

theorem Located.run {b : Word} {s : State} {xs : List (Fin 263)}
    (h : Located b s xs) : Segment b s (trace b s xs) (roll b s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,allow,tail⟩ := h
    have fetched := fetch_instruction image ⟨i.val,i.isLt⟩
    refine .step i pc live (by rw [pc]; exact fetched) (allowed.grantAt s i allow) ?_
    have step : (program b).evalInst instructions[i.val] s = scalar b s i.val := evalScalar b s i pc allow
    rw [step]
    exact ih tail

theorem Segment.append {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b t ys u) : Segment b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | step i pc live fetched grant _ ih => exact .step i pc live fetched grant (ih g)

@[simp] theorem fin0 : (0 : Fin 263).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 263).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 263).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 263).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 263).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 263).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 263).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 263).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 263).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 263).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 263).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 263).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 263).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 263).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 263).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 263).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 263).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 263).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 263).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 263).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 263).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 263).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 263).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 263).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 263).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 263).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 263).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 263).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 263).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 263).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 263).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 263).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 263).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 263).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 263).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 263).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 263).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 263).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 263).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 263).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 263).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 263).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 263).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 263).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 263).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 263).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 263).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 263).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 263).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 263).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 263).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 263).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 263).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 263).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 263).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 263).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 263).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 263).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 263).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 263).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 263).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 263).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 263).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 263).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 263).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 263).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 263).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 263).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 263).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 263).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 263).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 263).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 263).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 263).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 263).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 263).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 263).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 263).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 263).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 263).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 263).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 263).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 263).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 263).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 263).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 263).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 263).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 263).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 263).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 263).val = 89 := rfl
@[simp] theorem fin91 : (91 : Fin 263).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 263).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 263).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 263).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 263).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 263).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 263).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 263).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 263).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 263).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 263).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 263).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 263).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 263).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 263).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 263).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 263).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 263).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 263).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 263).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 263).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 263).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 263).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 263).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 263).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 263).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 263).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 263).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 263).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 263).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 263).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 263).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 263).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 263).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 263).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 263).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 263).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 263).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 263).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 263).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 263).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 263).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 263).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 263).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 263).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 263).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 263).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 263).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 263).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 263).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 263).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 263).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 263).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 263).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 263).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 263).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 263).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 263).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 263).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 263).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 263).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 263).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 263).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 263).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 263).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 263).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 263).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 263).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 263).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 263).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 263).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 263).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 263).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 263).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 263).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 263).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 263).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 263).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 263).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 263).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 263).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 263).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 263).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 263).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 263).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 263).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 263).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 263).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 263).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 263).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 263).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 263).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 263).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 263).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 263).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 263).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 263).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 263).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 263).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 263).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 263).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 263).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 263).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 263).val = 194 := rfl
@[simp] theorem fin195 : (195 : Fin 263).val = 195 := rfl
@[simp] theorem fin196 : (196 : Fin 263).val = 196 := rfl
@[simp] theorem fin197 : (197 : Fin 263).val = 197 := rfl
@[simp] theorem fin198 : (198 : Fin 263).val = 198 := rfl
@[simp] theorem fin199 : (199 : Fin 263).val = 199 := rfl
@[simp] theorem fin200 : (200 : Fin 263).val = 200 := rfl
@[simp] theorem fin201 : (201 : Fin 263).val = 201 := rfl
@[simp] theorem fin202 : (202 : Fin 263).val = 202 := rfl
@[simp] theorem fin203 : (203 : Fin 263).val = 203 := rfl
@[simp] theorem fin204 : (204 : Fin 263).val = 204 := rfl
@[simp] theorem fin205 : (205 : Fin 263).val = 205 := rfl
@[simp] theorem fin206 : (206 : Fin 263).val = 206 := rfl
@[simp] theorem fin207 : (207 : Fin 263).val = 207 := rfl
@[simp] theorem fin208 : (208 : Fin 263).val = 208 := rfl
@[simp] theorem fin209 : (209 : Fin 263).val = 209 := rfl
@[simp] theorem fin210 : (210 : Fin 263).val = 210 := rfl
@[simp] theorem fin211 : (211 : Fin 263).val = 211 := rfl
@[simp] theorem fin212 : (212 : Fin 263).val = 212 := rfl
@[simp] theorem fin213 : (213 : Fin 263).val = 213 := rfl
@[simp] theorem fin214 : (214 : Fin 263).val = 214 := rfl
@[simp] theorem fin215 : (215 : Fin 263).val = 215 := rfl
@[simp] theorem fin216 : (216 : Fin 263).val = 216 := rfl
@[simp] theorem fin217 : (217 : Fin 263).val = 217 := rfl
@[simp] theorem fin218 : (218 : Fin 263).val = 218 := rfl
@[simp] theorem fin219 : (219 : Fin 263).val = 219 := rfl
@[simp] theorem fin220 : (220 : Fin 263).val = 220 := rfl
@[simp] theorem fin221 : (221 : Fin 263).val = 221 := rfl
@[simp] theorem fin222 : (222 : Fin 263).val = 222 := rfl
@[simp] theorem fin223 : (223 : Fin 263).val = 223 := rfl
@[simp] theorem fin224 : (224 : Fin 263).val = 224 := rfl
@[simp] theorem fin225 : (225 : Fin 263).val = 225 := rfl
@[simp] theorem fin226 : (226 : Fin 263).val = 226 := rfl
@[simp] theorem fin227 : (227 : Fin 263).val = 227 := rfl
@[simp] theorem fin228 : (228 : Fin 263).val = 228 := rfl
@[simp] theorem fin229 : (229 : Fin 263).val = 229 := rfl
@[simp] theorem fin230 : (230 : Fin 263).val = 230 := rfl
@[simp] theorem fin231 : (231 : Fin 263).val = 231 := rfl
@[simp] theorem fin232 : (232 : Fin 263).val = 232 := rfl
@[simp] theorem fin233 : (233 : Fin 263).val = 233 := rfl
@[simp] theorem fin234 : (234 : Fin 263).val = 234 := rfl
@[simp] theorem fin235 : (235 : Fin 263).val = 235 := rfl
@[simp] theorem fin236 : (236 : Fin 263).val = 236 := rfl
@[simp] theorem fin237 : (237 : Fin 263).val = 237 := rfl
@[simp] theorem fin238 : (238 : Fin 263).val = 238 := rfl
@[simp] theorem fin239 : (239 : Fin 263).val = 239 := rfl
@[simp] theorem fin240 : (240 : Fin 263).val = 240 := rfl
@[simp] theorem fin241 : (241 : Fin 263).val = 241 := rfl
@[simp] theorem fin242 : (242 : Fin 263).val = 242 := rfl
@[simp] theorem fin243 : (243 : Fin 263).val = 243 := rfl
@[simp] theorem fin244 : (244 : Fin 263).val = 244 := rfl
@[simp] theorem fin245 : (245 : Fin 263).val = 245 := rfl
@[simp] theorem fin246 : (246 : Fin 263).val = 246 := rfl
@[simp] theorem fin247 : (247 : Fin 263).val = 247 := rfl
@[simp] theorem fin248 : (248 : Fin 263).val = 248 := rfl
@[simp] theorem fin249 : (249 : Fin 263).val = 249 := rfl
@[simp] theorem fin250 : (250 : Fin 263).val = 250 := rfl
@[simp] theorem fin251 : (251 : Fin 263).val = 251 := rfl
@[simp] theorem fin252 : (252 : Fin 263).val = 252 := rfl
@[simp] theorem fin253 : (253 : Fin 263).val = 253 := rfl
@[simp] theorem fin254 : (254 : Fin 263).val = 254 := rfl
@[simp] theorem fin255 : (255 : Fin 263).val = 255 := rfl
@[simp] theorem fin256 : (256 : Fin 263).val = 256 := rfl
@[simp] theorem fin257 : (257 : Fin 263).val = 257 := rfl
@[simp] theorem fin258 : (258 : Fin 263).val = 258 := rfl
@[simp] theorem fin259 : (259 : Fin 263).val = 259 := rfl
@[simp] theorem fin260 : (260 : Fin 263).val = 260 := rfl
@[simp] theorem fin261 : (261 : Fin 263).val = 261 := rfl
@[simp] theorem fin262 : (262 : Fin 263).val = 262 := rfl
@[simp] theorem fin90 : (90 : Fin 263).val = 90 := rfl

theorem segment_unique {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | step i pc live fetch grant rest ih =>
    cases g with
    | stop => simp at len
    | step j _ _ fetch' _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)



end Libp2p.YamuxFrame.ARM64
