import Requirements.ConnOutX86_64Equal
import Proofs.ConnOutX86_64Tail

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

open VarintPut.X86_64 (Within)
theorem safe (e : Boundary r b s q) : Safe b s q := by
  let read := fun a => stackByte s a ∨ Region s.regs.rsp 8 a
  have fixed (k : Nat) (hk : k+8 ≤ 168) (j : Nat) (hj : j < 8) :
      read (address (address (frame s) k) j) := .inl (frameAt s k hk ⟨j,hj,rfl⟩)
  have start (j : Nat) (hj : j < 8) : stackByte s (address (frame s) j) := top s ⟨j,hj,rfl⟩
  have sl (j : Nat) (hj : j < 8) : stackByte s (address (slot s) j) := .inr ⟨j,hj,rfl⟩
  intro o ho
  have loop (f : fits q) (i k : Nat) (lim : i+k = q.message.total)
      (h : o ∈ copying b (frame s+24) (dest s.regs.rdi q) i k) :
      Within read (changed s q) o := by
    induction k generalizing i with
    | zero =>
      simp [copying] at h
      rcases h with rfl|rfl <;> simp [Within]
    | succ k ih =>
      rcases List.mem_append.mp h with h|h
      · simp at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Within]
        · have := (size e.valid).2
          exact .inl (.inl (asRegion.mp (subrange 24 (by decide : 24+136 ≤ 168) (atAddr _ (by omega)))))
        · exact .inr ⟨f,.inr (.inr ⟨i,by omega,rfl⟩)⟩
      · exact ih (i+1) (by omega) h
  by_cases h : fits q ∧ o ∈ copying b (frame s+24) (dest s.regs.rdi q) 0 q.message.total
  · exact loop h.1 0 _ (Nat.zero_add _) h.2
  have ordinary : o ∈ initial b s ∨ o ∈ between b s ∨ o ∈ branchTrace b ∨ o ∈ prepare b s ∨
      o ∈ restore b s := by
    by_cases f : fits q <;> simp only [localTrace,afterCall,f,if_true,if_false,
      List.mem_append,List.mem_singleton,List.not_mem_nil] at ho <;> grind
  simp [initial,between,branchTrace,prepare,restore] at ordinary
  rcases ordinary with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)|(rfl|rfl)|
    (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl) <;> simp [Within]
  all_goals
    intro j hj
    first | exact Or.inl (start j hj) | exact Or.inl (sl j hj) | exact fixed 8 (by decide) j hj
          | exact fixed 16 (by decide) j hj | exact Or.inr ⟨j,hj,rfl⟩

end Libp2p.ConnOut.X86_64
