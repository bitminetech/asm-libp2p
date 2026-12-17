import Proofs.SeenAddX86_64Steps
import Models.SeenAddX86_64Segments

namespace Libp2p.SeenAdd.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 58) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 58) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 58) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 12 → canonical (s.rip + 49302#64) = true) ∧
      (i.val = 17 → canonical (s.rip + 18446744073709550913#64) = true) ∧
      (i.val = 57 → canonical (ret s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 58)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,c1,c2,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [instructionEffect i s live c1 c2 ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem Segment.append {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b t ys u) : Segment r b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | next i pc live fetched grant exec _ ih => exact .next i pc live fetched grant exec (ih g)

@[simp] theorem fin0 : (0 : Fin 58).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 58).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 58).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 58).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 58).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 58).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 58).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 58).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 58).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 58).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 58).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 58).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 58).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 58).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 58).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 58).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 58).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 58).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 58).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 58).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 58).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 58).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 58).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 58).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 58).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 58).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 58).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 58).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 58).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 58).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 58).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 58).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 58).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 58).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 58).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 58).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 58).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 58).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 58).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 58).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 58).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 58).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 58).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 58).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 58).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 58).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 58).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 58).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 58).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 58).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 58).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 58).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 58).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 58).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 58).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 58).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 58).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 58).val = 57 := rfl

theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

end Libp2p.SeenAdd.X86_64
