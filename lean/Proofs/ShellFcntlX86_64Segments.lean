import Proofs.ShellFcntlX86_64Effect
import Models.ShellFcntlX86_64Contract

namespace Libp2p.ShellFcntl.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 13) → Cpu
  | [] => s
  | i::rest => roll (effect s i.val) rest

def trace (s : Cpu) : List (Fin 13) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect s i.val) rest

def Located (b : Val) (s : Cpu) : List (Fin 13) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 6 → canonical (s.rip+5+16) = true) ∧
      (i.val = 12 → canonical (ret s) = true) ∧ Located b (effect s i.val) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 13)} {r : Rights}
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

@[simp] theorem fin12 : (12 : Fin 13).val = 12 := rfl
@[simp] theorem fin0 : (0 : Fin 13).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 13).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 13).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 13).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 13).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 13).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 13).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 13).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 13).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 13).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 13).val = 10 := rfl

@[simp] theorem fin11 : (11 : Fin 13).val = 11 := rfl

end Libp2p.ShellFcntl.X86_64
