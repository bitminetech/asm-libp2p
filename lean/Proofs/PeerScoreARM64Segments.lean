import Proofs.PeerScoreARM64SegmentsPart3
import Proofs.PeerScoreARM64SegmentsPart2
import Proofs.PeerScoreARM64SegmentsPart1
import Proofs.PeerScoreARM64SegmentsPart0
import Proofs.PeerScoreARM64Steps
import Models.PeerScoreARM64Contract

namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 139) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 139) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 139) → Prop
  | [] => True
  | i::rest => s.pc = address b (4 * i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 139) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  by_cases h0 : i.val < 36
  · exact allowed.grantAt0 s i h (by omega)
  by_cases h1 : i.val < 72
  · exact allowed.grantAt1 s i h (by omega)
  by_cases h2 : i.val < 108
  · exact allowed.grantAt2 s i h (by omega)
  have bound : i.val < 139 := i.isLt
  exact allowed.grantAt3 s i h (by omega)

theorem Located.run {b : Word} {s : State} {xs : List (Fin 139)}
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

@[simp] theorem fin0 : (0 : Fin 139).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 139).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 139).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 139).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 139).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 139).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 139).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 139).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 139).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 139).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 139).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 139).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 139).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 139).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 139).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 139).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 139).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 139).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 139).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 139).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 139).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 139).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 139).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 139).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 139).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 139).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 139).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 139).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 139).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 139).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 139).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 139).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 139).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 139).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 139).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 139).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 139).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 139).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 139).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 139).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 139).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 139).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 139).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 139).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 139).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 139).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 139).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 139).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 139).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 139).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 139).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 139).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 139).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 139).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 139).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 139).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 139).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 139).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 139).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 139).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 139).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 139).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 139).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 139).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 139).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 139).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 139).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 139).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 139).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 139).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 139).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 139).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 139).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 139).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 139).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 139).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 139).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 139).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 139).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 139).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 139).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 139).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 139).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 139).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 139).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 139).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 139).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 139).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 139).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 139).val = 89 := rfl
@[simp] theorem fin91 : (91 : Fin 139).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 139).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 139).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 139).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 139).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 139).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 139).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 139).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 139).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 139).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 139).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 139).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 139).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 139).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 139).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 139).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 139).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 139).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 139).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 139).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 139).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 139).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 139).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 139).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 139).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 139).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 139).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 139).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 139).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 139).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 139).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 139).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 139).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 139).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 139).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 139).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 139).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 139).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 139).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 139).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 139).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 139).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 139).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 139).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 139).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 139).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 139).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 139).val = 138 := rfl
@[simp] theorem fin90 : (90 : Fin 139).val = 90 := rfl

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



end Libp2p.PeerScore.ARM64
