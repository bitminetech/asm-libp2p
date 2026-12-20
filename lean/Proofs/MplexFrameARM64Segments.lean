import Proofs.MplexFrameARM64SegmentsPart5
import Proofs.MplexFrameARM64SegmentsPart4
import Proofs.MplexFrameARM64SegmentsPart3
import Proofs.MplexFrameARM64SegmentsPart2
import Proofs.MplexFrameARM64SegmentsPart1
import Proofs.MplexFrameARM64SegmentsPart0
import Proofs.MplexFrameARM64Steps
import Models.MplexFrameARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 100000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 195) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 195) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 195) → Prop
  | [] => True
  | i::rest => s.pc = address b (4 * i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 195) (h : allowed s i.val) :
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
  have bound : i.val < 195 := i.isLt
  exact allowed.grantAt5 s i h (by omega)

theorem Located.run {b : Word} {s : State} {xs : List (Fin 195)}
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

@[simp] theorem fin0 : (0 : Fin 195).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 195).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 195).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 195).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 195).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 195).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 195).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 195).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 195).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 195).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 195).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 195).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 195).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 195).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 195).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 195).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 195).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 195).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 195).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 195).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 195).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 195).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 195).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 195).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 195).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 195).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 195).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 195).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 195).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 195).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 195).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 195).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 195).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 195).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 195).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 195).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 195).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 195).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 195).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 195).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 195).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 195).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 195).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 195).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 195).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 195).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 195).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 195).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 195).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 195).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 195).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 195).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 195).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 195).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 195).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 195).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 195).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 195).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 195).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 195).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 195).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 195).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 195).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 195).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 195).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 195).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 195).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 195).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 195).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 195).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 195).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 195).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 195).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 195).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 195).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 195).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 195).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 195).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 195).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 195).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 195).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 195).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 195).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 195).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 195).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 195).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 195).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 195).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 195).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 195).val = 89 := rfl
@[simp] theorem fin91 : (91 : Fin 195).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 195).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 195).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 195).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 195).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 195).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 195).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 195).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 195).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 195).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 195).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 195).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 195).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 195).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 195).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 195).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 195).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 195).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 195).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 195).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 195).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 195).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 195).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 195).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 195).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 195).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 195).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 195).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 195).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 195).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 195).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 195).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 195).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 195).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 195).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 195).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 195).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 195).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 195).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 195).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 195).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 195).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 195).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 195).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 195).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 195).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 195).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 195).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 195).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 195).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 195).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 195).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 195).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 195).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 195).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 195).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 195).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 195).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 195).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 195).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 195).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 195).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 195).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 195).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 195).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 195).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 195).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 195).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 195).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 195).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 195).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 195).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 195).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 195).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 195).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 195).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 195).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 195).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 195).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 195).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 195).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 195).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 195).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 195).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 195).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 195).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 195).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 195).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 195).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 195).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 195).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 195).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 195).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 195).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 195).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 195).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 195).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 195).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 195).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 195).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 195).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 195).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 195).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 195).val = 194 := rfl
@[simp] theorem fin90 : (90 : Fin 195).val = 90 := rfl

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



end Libp2p.MplexFrame.ARM64
