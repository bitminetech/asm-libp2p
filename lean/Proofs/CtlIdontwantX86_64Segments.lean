import Proofs.CtlIdontwantX86_64Steps
import Models.CtlIdontwantX86_64Contract

namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 133) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 133) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 133) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 132 → canonical (ret s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 133)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [instructionEffect i s live ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem Segment.append {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b t ys u) : Segment r b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | next i pc live fetched grant exec _ ih => exact .next i pc live fetched grant exec (ih g)

@[simp] theorem fin0 : (0 : Fin 133).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 133).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 133).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 133).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 133).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 133).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 133).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 133).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 133).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 133).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 133).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 133).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 133).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 133).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 133).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 133).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 133).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 133).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 133).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 133).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 133).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 133).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 133).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 133).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 133).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 133).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 133).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 133).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 133).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 133).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 133).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 133).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 133).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 133).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 133).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 133).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 133).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 133).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 133).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 133).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 133).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 133).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 133).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 133).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 133).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 133).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 133).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 133).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 133).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 133).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 133).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 133).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 133).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 133).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 133).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 133).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 133).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 133).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 133).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 133).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 133).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 133).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 133).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 133).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 133).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 133).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 133).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 133).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 133).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 133).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 133).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 133).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 133).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 133).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 133).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 133).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 133).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 133).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 133).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 133).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 133).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 133).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 133).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 133).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 133).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 133).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 133).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 133).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 133).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 133).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 133).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 133).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 133).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 133).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 133).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 133).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 133).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 133).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 133).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 133).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 133).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 133).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 133).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 133).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 133).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 133).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 133).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 133).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 133).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 133).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 133).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 133).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 133).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 133).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 133).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 133).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 133).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 133).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 133).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 133).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 133).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 133).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 133).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 133).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 133).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 133).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 133).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 133).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 133).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 133).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 133).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 133).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 133).val = 132 := rfl

theorem segment_unique {r : Rights} {b dest : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (out : ∀ off ∈ offsets, b+word off ≠ dest)
    (ht : t.rip = dest) (hu : u.rip = dest) : t = u := by
  have outside (i : Fin 133) : b+word offsets[i.val]! ≠ dest := by
    have bound : i.val < offsets.length := i.isLt
    simp only [getElem!_pos,bound]
    exact out _ (List.getElem_mem _)
  induction h generalizing u ys with
  | stop =>
    cases g with
    | stop => rfl
    | next j pc => exact False.elim (outside j (pc.symm.trans ht))
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => exact False.elim (outside i (pc.symm.trans hu))
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' ht hu

end Libp2p.CtlIdontwant.X86_64
