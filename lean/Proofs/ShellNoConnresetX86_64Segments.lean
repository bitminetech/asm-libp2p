import Proofs.ShellNoConnresetX86_64Effect
import Models.ShellNoConnresetX86_64Contract

namespace Libp2p.ShellNoConnreset.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 20) → Cpu
  | [] => s
  | i::rest => roll (effect s i.val) rest

def trace (s : Cpu) : List (Fin 20) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect s i.val) rest

def Located (b : Val) (s : Cpu) : List (Fin 20) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 13 → canonical (s.rip+5+0x3a2df) = true) ∧
      (i.val = 19 → canonical (ret s) = true) ∧ Located b (effect s i.val) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 20)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,call,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [retire i s live call ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

@[simp] theorem fin12 : (12 : Fin 20).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 20).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 20).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 20).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 20).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 20).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 20).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 20).val = 19 := rfl
@[simp] theorem fin0 : (0 : Fin 20).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 20).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 20).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 20).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 20).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 20).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 20).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 20).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 20).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 20).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 20).val = 10 := rfl

@[simp] theorem fin11 : (11 : Fin 20).val = 11 := rfl

end Libp2p.ShellNoConnreset.X86_64
