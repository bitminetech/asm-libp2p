import Proofs.QuicEmitARM64Grant0
import Proofs.QuicEmitARM64Grant16
import Proofs.QuicEmitARM64Grant32
import Proofs.QuicEmitARM64Grant48
import Proofs.QuicEmitARM64Grant64
import Proofs.QuicEmitARM64Grant80
import Proofs.QuicEmitARM64Grant96
import Proofs.QuicEmitARM64Grant112
import Proofs.QuicEmitARM64Grant128
import Proofs.QuicEmitARM64Grant144
import Proofs.QuicEmitARM64Steps
import Models.QuicEmitARM64Segments

namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 158) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 158) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 158) → Prop
  | [] => True
  | i::rest => s.pc = address b (4 * i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ s.spAligned = true ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 158) (aligned : s.spAligned = true) (h0 : allowed s i.val) :
    grant s instructions[i.val] := by
  have idx : (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15) ∨ (i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 ∨ i.val = 31) ∨ (i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨ i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨ i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨ i.val = 46 ∨ i.val = 47) ∨ (i.val = 48 ∨ i.val = 49 ∨ i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨ i.val = 55 ∨ i.val = 56 ∨ i.val = 57 ∨ i.val = 58 ∨ i.val = 59 ∨ i.val = 60 ∨ i.val = 61 ∨ i.val = 62 ∨ i.val = 63) ∨ (i.val = 64 ∨ i.val = 65 ∨ i.val = 66 ∨ i.val = 67 ∨ i.val = 68 ∨ i.val = 69 ∨ i.val = 70 ∨ i.val = 71 ∨ i.val = 72 ∨ i.val = 73 ∨ i.val = 74 ∨ i.val = 75 ∨ i.val = 76 ∨ i.val = 77 ∨ i.val = 78 ∨ i.val = 79) ∨ (i.val = 80 ∨ i.val = 81 ∨ i.val = 82 ∨ i.val = 83 ∨ i.val = 84 ∨ i.val = 85 ∨ i.val = 86 ∨ i.val = 87 ∨ i.val = 88 ∨ i.val = 89 ∨ i.val = 90 ∨ i.val = 91 ∨ i.val = 92 ∨ i.val = 93 ∨ i.val = 94 ∨ i.val = 95) ∨ (i.val = 96 ∨ i.val = 97 ∨ i.val = 98 ∨ i.val = 99 ∨ i.val = 100 ∨ i.val = 101 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 105 ∨ i.val = 106 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 109 ∨ i.val = 110 ∨ i.val = 111) ∨ (i.val = 112 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 115 ∨ i.val = 116 ∨ i.val = 117 ∨ i.val = 118 ∨ i.val = 119 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 122 ∨ i.val = 123 ∨ i.val = 124 ∨ i.val = 125 ∨ i.val = 126 ∨ i.val = 127) ∨ (i.val = 128 ∨ i.val = 129 ∨ i.val = 130 ∨ i.val = 131 ∨ i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨ i.val = 136 ∨ i.val = 137 ∨ i.val = 138 ∨ i.val = 139 ∨ i.val = 140 ∨ i.val = 141 ∨ i.val = 142 ∨ i.val = 143) ∨ (i.val = 144 ∨ i.val = 145 ∨ i.val = 146 ∨ i.val = 147 ∨ i.val = 148 ∨ i.val = 149 ∨ i.val = 150 ∨ i.val = 151 ∨ i.val = 152 ∨ i.val = 153 ∨ i.val = 154 ∨ i.val = 155 ∨ i.val = 156 ∨ i.val = 157) := by
    have hi : i.val < 158 := i.isLt
    omega
  rcases idx with h | h | h | h | h | h | h | h | h | h
  · exact allowed.grantAt0 s i h aligned h0
  · exact allowed.grantAt16 s i h aligned h0
  · exact allowed.grantAt32 s i h aligned h0
  · exact allowed.grantAt48 s i h aligned h0
  · exact allowed.grantAt64 s i h aligned h0
  · exact allowed.grantAt80 s i h aligned h0
  · exact allowed.grantAt96 s i h aligned h0
  · exact allowed.grantAt112 s i h aligned h0
  · exact allowed.grantAt128 s i h aligned h0
  · exact allowed.grantAt144 s i h aligned h0

theorem Located.run {b : Word} {s : State} {xs : List (Fin 158)}
    (h : Located b s xs) : Segment b s (trace b s xs) (roll b s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,aligned,allow,tail⟩ := h
    have fetched := fetch_instruction image ⟨i.val,i.isLt⟩
    refine .step i pc live (by rw [pc]; exact fetched) (allowed.grantAt s i aligned allow) ?_
    have step : (program b).evalInst instructions[i.val] s = scalar b s i.val := evalScalar b s i pc allow
    rw [step]
    exact ih tail

theorem Segment.append {b : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b t ys u) : Segment b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | step i pc live fetched grant _ ih => exact .step i pc live fetched grant (ih g)

@[simp] theorem fin0 : (0 : Fin 158).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 158).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 158).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 158).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 158).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 158).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 158).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 158).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 158).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 158).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 158).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 158).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 158).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 158).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 158).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 158).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 158).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 158).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 158).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 158).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 158).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 158).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 158).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 158).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 158).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 158).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 158).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 158).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 158).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 158).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 158).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 158).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 158).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 158).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 158).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 158).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 158).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 158).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 158).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 158).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 158).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 158).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 158).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 158).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 158).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 158).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 158).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 158).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 158).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 158).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 158).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 158).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 158).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 158).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 158).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 158).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 158).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 158).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 158).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 158).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 158).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 158).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 158).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 158).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 158).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 158).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 158).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 158).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 158).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 158).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 158).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 158).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 158).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 158).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 158).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 158).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 158).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 158).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 158).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 158).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 158).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 158).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 158).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 158).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 158).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 158).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 158).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 158).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 158).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 158).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 158).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 158).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 158).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 158).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 158).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 158).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 158).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 158).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 158).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 158).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 158).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 158).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 158).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 158).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 158).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 158).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 158).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 158).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 158).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 158).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 158).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 158).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 158).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 158).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 158).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 158).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 158).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 158).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 158).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 158).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 158).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 158).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 158).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 158).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 158).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 158).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 158).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 158).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 158).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 158).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 158).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 158).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 158).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 158).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 158).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 158).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 158).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 158).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 158).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 158).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 158).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 158).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 158).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 158).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 158).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 158).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 158).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 158).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 158).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 158).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 158).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 158).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 158).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 158).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 158).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 158).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 158).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 158).val = 157 := rfl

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


end Libp2p.QuicEmit.ARM64
