import Proofs.CandidatesX86_64Steps
import Models.CandidatesX86_64Contract

namespace Libp2p.Candidates.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 86) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 86) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 86) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 85 → canonical (ret s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 86)} {r : Rights}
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

@[simp] theorem fin0 : (0 : Fin 86).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 86).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 86).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 86).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 86).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 86).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 86).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 86).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 86).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 86).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 86).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 86).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 86).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 86).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 86).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 86).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 86).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 86).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 86).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 86).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 86).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 86).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 86).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 86).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 86).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 86).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 86).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 86).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 86).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 86).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 86).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 86).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 86).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 86).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 86).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 86).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 86).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 86).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 86).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 86).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 86).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 86).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 86).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 86).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 86).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 86).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 86).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 86).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 86).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 86).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 86).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 86).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 86).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 86).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 86).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 86).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 86).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 86).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 86).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 86).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 86).val = 60 := rfl
@[simp] theorem fin62 : (62 : Fin 86).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 86).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 86).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 86).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 86).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 86).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 86).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 86).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 86).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 86).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 86).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 86).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 86).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 86).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 86).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 86).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 86).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 86).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 86).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 86).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 86).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 86).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 86).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 86).val = 85 := rfl
@[simp] theorem fin61 : (61 : Fin 86).val = 61 := rfl

theorem segment_unique {r : Rights} {b dest : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (out : ∀ off ∈ offsets, b+word off ≠ dest)
    (ht : t.rip = dest) (hu : u.rip = dest) : t = u := by
  have outside (i : Fin 86) : b+word offsets[i.val]! ≠ dest := by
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

end Libp2p.Candidates.X86_64
