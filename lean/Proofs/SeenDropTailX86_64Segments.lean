import Proofs.SeenDropTailX86_64Steps
import Models.SeenDropTailX86_64Contract

namespace Libp2p.SeenDropTail.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 6) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 6) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 6) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 3 → canonical (ret s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 6)} {r : Rights}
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

@[simp] theorem fin0 : (0 : Fin 6).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 6).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 6).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 6).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 6).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 6).val = 5 := rfl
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


end Libp2p.SeenDropTail.X86_64
