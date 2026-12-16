import Proofs.OnPartialScoreX86_64Steps
import Models.OnPartialScoreX86_64Segments

namespace Libp2p.OnPartialScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 36) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 36) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 36) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 19 → canonical (s.rip + 18446744073709507735#64) = true) ∧
      (i.val = 30 → canonical (s.rip + 18446744073709538067#64) = true) ∧
      (i.val = 32 → canonical (s.rip + 1868#64) = true) ∧
      (i.val = 35 → canonical (ret s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 36)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,c1,c2,c3,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [instructionEffect i s live c1 c2 c3 ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem Segment.append {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b t ys u) : Segment r b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | next i pc live fetched grant exec _ ih => exact .next i pc live fetched grant exec (ih g)

@[simp] theorem fin0 : (0 : Fin 36).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 36).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 36).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 36).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 36).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 36).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 36).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 36).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 36).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 36).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 36).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 36).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 36).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 36).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 36).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 36).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 36).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 36).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 36).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 36).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 36).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 36).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 36).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 36).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 36).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 36).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 36).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 36).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 36).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 36).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 36).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 36).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 36).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 36).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 36).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 36).val = 35 := rfl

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

end Libp2p.OnPartialScore.X86_64
