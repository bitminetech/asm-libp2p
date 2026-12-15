import Requirements.ConnOutARM64Equal
import Proofs.ConnOutARM64Tail

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

theorem safe (e : CallBoundary b s q) : Safe b s q := by
  intro o ho p n
  have limited := (size e.valid).2
  have fixed (k : Nat) (hk : k+8 ≤ 176) (j : Fin 8) :
      stackByte s (address (address (frame s) k) j.val) := frameWord s k hk ⟨j,rfl⟩
  have first (j : Fin 8) : stackByte s (address (frame s) j.val) := atAddr _ (by omega)
  have loop (f : fits q) (i k : Nat) (lim : i+k = q.message.total)
      (h : o ∈ copying b (frame s+40) (dest (s.readReg64 .x0) q) i k) :
      (Access.read p n ∈ o.2 → ∀ j : Fin n, stackByte s (address p j.val)) ∧
      (Access.write p n ∈ o.2 → ∀ j : Fin n, changed s q (address p j.val)) := by
    induction k generalizing i with
    | zero =>
      simp [copying] at h
      rcases h with rfl|rfl <;> simp
    | succ k ih =>
      rcases List.mem_append.mp h with h|h
      · simp at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        · rintro rfl rfl j
          have z : j.val = 0 := by omega
          simp [address,z]
          exact subrange 40 (by decide : 40+136 ≤ 176) (atAddr _ (by omega))
        · rintro rfl rfl j
          have z : j.val = 0 := by omega
          simp [address,z]
          exact .inr ⟨f,.inr (.inr (atAddr _ (by omega)))⟩
      · exact ih (i+1) (by omega) h
  by_cases h : fits q ∧ o ∈ copying b (frame s+40) (dest (s.readReg64 .x0) q) 0 q.message.total
  · exact loop h.1 0 _ (Nat.zero_add _) h.2
  have ordinary : o ∈ initial b s ∨ o ∈ between b s ∨ o = (b+40,[]) ∨ o ∈ prepare b s ∨
      o ∈ restore b s := by
    by_cases f : fits q <;> simp only [localTrace,afterCall,f,if_true,if_false,
      List.mem_append,List.mem_singleton,List.not_mem_nil] at ho <;> grind
  simp [initial,between,prepare,restore] at ordinary
  rcases ordinary with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)|rfl|
    (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl) <;> simp
  all_goals first | (rintro rfl rfl j) | (rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) j)
  all_goals
    first | exact Or.inl (first j) | exact Or.inl (fixed 8 (by decide) j) | exact first j
          | exact fixed 8 (by decide) j | exact fixed 16 (by decide) j
          | exact fixed 24 (by decide) j | exact fixed 32 (by decide) j
          | exact Or.inl (fixed 16 (by decide) j)

end Libp2p.ConnOut.ARM64
