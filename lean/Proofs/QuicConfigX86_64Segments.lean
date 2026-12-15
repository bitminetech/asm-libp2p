import Proofs.QuicConfigX86_64Steps
import Models.QuicConfigX86_64Contract

namespace Libp2p.QuicConfig.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 46) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 46) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 46) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 45 → canonical (ret s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 46)} {r : Rights}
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

@[simp] theorem fin0 : (0 : Fin 46).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 46).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 46).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 46).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 46).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 46).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 46).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 46).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 46).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 46).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 46).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 46).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 46).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 46).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 46).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 46).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 46).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 46).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 46).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 46).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 46).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 46).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 46).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 46).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 46).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 46).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 46).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 46).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 46).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 46).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 46).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 46).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 46).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 46).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 46).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 46).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 46).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 46).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 46).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 46).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 46).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 46).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 46).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 46).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 46).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 46).val = 45 := rfl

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


def path : List (Fin 46) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]

end Libp2p.QuicConfig.X86_64
