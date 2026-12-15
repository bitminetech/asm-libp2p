import Proofs.ConnOutX86_64Steps
import Models.ConnOutX86_64Contract

namespace Libp2p.ConnOut.X86_64
open X86
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 26) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 26) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 26) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧ (i.val = 4 → canonical (s.rip + 5 + msDelta) = true) ∧
      (i.val = 8 → canonical (s.rip + 5 + noiseDelta) = true) ∧
      (i.val = 25 → canonical (link s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 26)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,call,noise,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [instructionEffect i s live call noise ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem Segment.append {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b t ys u) : Segment r b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | next i pc live fetched grant exec _ ih => exact .next i pc live fetched grant exec (ih g)

@[simp] theorem fin0 : (0 : Fin 26).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 26).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 26).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 26).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 26).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 26).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 26).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 26).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 26).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 26).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 26).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 26).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 26).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 26).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 26).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 26).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 26).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 26).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 26).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 26).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 26).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 26).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 26).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 26).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 26).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 26).val = 25 := rfl
end Libp2p.ConnOut.X86_64
