import Proofs.CtlIdontwantARM64Steps
import Models.CtlIdontwantARM64Contract

namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open Arm64
open PeerRelease.ARM64 (Observation)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def roll (b : Word) (s : State) : List (Fin 130) → State
  | [] => s
  | i::rest => roll b (scalar b s i.val) rest

def trace (b : Word) (s : State) : List (Fin 130) → List Observation
  | [] => []
  | i::rest => (s.pc,accesses s instructions[i.val]) :: trace b (scalar b s i.val) rest

def Located (b : Word) (s : State) : List (Fin 130) → Prop
  | [] => True
  | i::rest => s.pc = address b (4*i.val) ∧ s.status = .Running ∧
      HasImage b s.mem ∧ allowed s i.val ∧ Located b (scalar b s i.val) rest

theorem allowed.grantAt (s : State) (i : Fin 130) (h : allowed s i.val) :
    grant s instructions[i.val] := by
  obtain ⟨i,hi⟩ := i
  change i < 130 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ] at *
  all_goals simp [allowed,grant,PeerRelease.ARM64.permitted,instructions,address,r64,evalAddrMode,extendVal,
    State.readReg64,BitVec.sub_eq_add_neg,BitVec.add_assoc] at h ⊢
  all_goals first | exact h | exact h.2 | trivial

theorem Located.run {b : Word} {s : State} {xs : List (Fin 130)}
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

@[simp] theorem fin0 : (0 : Fin 130).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 130).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 130).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 130).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 130).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 130).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 130).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 130).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 130).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 130).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 130).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 130).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 130).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 130).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 130).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 130).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 130).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 130).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 130).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 130).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 130).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 130).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 130).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 130).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 130).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 130).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 130).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 130).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 130).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 130).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 130).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 130).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 130).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 130).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 130).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 130).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 130).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 130).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 130).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 130).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 130).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 130).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 130).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 130).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 130).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 130).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 130).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 130).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 130).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 130).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 130).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 130).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 130).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 130).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 130).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 130).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 130).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 130).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 130).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 130).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 130).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 130).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 130).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 130).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 130).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 130).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 130).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 130).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 130).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 130).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 130).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 130).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 130).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 130).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 130).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 130).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 130).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 130).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 130).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 130).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 130).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 130).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 130).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 130).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 130).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 130).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 130).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 130).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 130).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 130).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 130).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 130).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 130).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 130).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 130).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 130).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 130).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 130).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 130).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 130).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 130).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 130).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 130).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 130).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 130).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 130).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 130).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 130).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 130).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 130).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 130).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 130).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 130).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 130).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 130).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 130).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 130).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 130).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 130).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 130).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 130).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 130).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 130).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 130).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 130).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 130).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 130).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 130).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 130).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 130).val = 129 := rfl

theorem segment_unique {b dest : Word} {s t u : State} {xs ys : List Observation}
    (h : Segment b s xs t) (g : Segment b s ys u) (out : ∀ i : Fin 130, dest ≠ b+word (4*i.val))
    (ht : t.pc = dest) (hu : u.pc = dest) : t = u := by
  induction h generalizing u ys with
  | stop =>
    cases g with
    | stop => rfl
    | step j pc => exact False.elim (out j (ht.symm.trans pc))
  | step i pc live fetch grant rest ih =>
    cases g with
    | stop => exact False.elim (out i (hu.symm.trans pc))
    | step j _ _ fetch' _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' ht hu

end Libp2p.CtlIdontwant.ARM64
