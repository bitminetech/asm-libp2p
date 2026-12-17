import Proofs.ShellUdpSocketX86_64WindowsEffect
import Models.ShellUdpSocketX86_64WindowsContract

namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 28) → Cpu
  | [] => s
  | i::rest => roll (effect s i.val) rest

def trace (s : Cpu) : List (Fin 28) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect s i.val) rest

def Located (b : Val) (s : Cpu) : List (Fin 28) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 5 → canonical (s.rip+5+238324) = true) ∧
      (i.val = 10 → canonical (s.rip+5+18446744073709551105) = true) ∧
      (i.val = 14 → canonical (s.rip+5+18446744073709551458) = true) ∧
      (i.val = 16 → canonical (s.rip+5+238187) = true) ∧
      (i.val = 24 → canonical (s.rip+5+238224) = true) ∧
      (i.val = 27 → canonical (ret s) = true) ∧ Located b (effect s i.val) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 28)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,c5,c10,c14,c16,c24,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [retire i s live c5 c10 c14 c16 c24 ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

@[simp] theorem fin0 : (0 : Fin 28).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 28).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 28).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 28).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 28).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 28).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 28).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 28).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 28).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 28).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 28).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 28).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 28).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 28).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 28).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 28).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 28).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 28).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 28).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 28).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 28).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 28).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 28).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 28).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 28).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 28).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 28).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 28).val = 27 := rfl

theorem segment_unique {xs ys : List Observation}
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

end Libp2p.ShellUdpSocket.X86_64.Windows
