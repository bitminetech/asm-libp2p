import Proofs.ScoreDecayX86_64Steps
import Models.ScoreDecayX86_64Segments

namespace Libp2p.ScoreDecay.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)
set_option maxRecDepth 10000

def roll (s : Cpu) : List (Fin 66) → Cpu
  | [] => s
  | i::rest => roll (effect i s) rest

def trace (s : Cpu) : List (Fin 66) → List Observation
  | [] => []
  | i::rest => observationAt s i.val :: trace (effect i s) rest

def Located (b : Val) (s : Cpu) : List (Fin 66) → Prop
  | [] => True
  | i::rest => s.rip = b + BitVec.ofNat 64 offsets[i.val]! ∧ s.ms = none ∧
      ImageLoaded b s.mem ∧
      (i.val = 33 → canonical (s.rip + 18446744073709551414#64) = true) ∧
      (i.val = 37 → canonical (s.rip + 18446744073709551391#64) = true) ∧
      (i.val = 41 → canonical (s.rip + 18446744073709551368#64) = true) ∧
      (i.val = 45 → canonical (s.rip + 18446744073709551345#64) = true) ∧
      (i.val = 53 → canonical (s.rip + 18446744073709551299#64) = true) ∧
      (i.val = 65 → canonical (ret s) = true) ∧ Located b (effect i s) rest

theorem Located.run {b : Val} {s : Cpu} {xs : List (Fin 66)} {r : Rights}
    (h : Located b s xs) (code : CodeRights r b) (ok : ∀ o ∈ trace s xs, permits r o) :
    Segment r b s (trace s xs) (roll s xs) := by
  induction xs generalizing s with
  | nil => exact .stop _
  | cons i rest ih =>
    obtain ⟨pc,live,image,c1,c2,c3,c4,c5,ret,tail⟩ := h
    have bound : i.val < offsets.length := i.isLt
    refine .next i pc live (fetch_site _ _ _ bound image (by simpa [getElem!_pos, bound] using pc))
      (ok _ (List.mem_cons_self)) (by rw [pc]; exact code i) ?_
    rw [instructionEffect i s live c1 c2 c3 c4 c5 ret]
    exact ih tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))

theorem Segment.append {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b t ys u) : Segment r b s (xs ++ ys) u := by
  induction h with
  | stop => exact g
  | next i pc live fetched grant exec _ ih => exact .next i pc live fetched grant exec (ih g)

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

end Libp2p.ScoreDecay.X86_64
