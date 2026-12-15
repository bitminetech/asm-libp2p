import Proofs.PeerEvictX86_64Finish

namespace Libp2p.PeerEvict.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Observation Region Within)
open ShellAddress.X86_64 (widened)
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t : Cpu} {q : Request} {i : Nat}


theorem safe (h : Resume b s t q) : Safe b s q := by
  have head : ∀ o ∈ initial b s, Within (Readable s q) (changed s q) o := by
    simp [initial,Within]
    intro j hj
    refine .inr (.inr (.inl ⟨8+j,by omega,?_⟩))
    simp [BitVec.ofNat_add,BitVec.add_assoc]
  have body (n : Nat) (hn : n ≤ q.count) :
      ∀ o ∈ scan b s q n, Within (Readable s q) (changed s q) o := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      intro o ho
      rcases List.mem_append.mp ho with v|v
      · have rd (k m : Nat) (ok : k + m ≤ 184) (j : Nat) (hj : j < m) :
            Readable s q (peer s.regs.rdx n + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
          exact .inr (.inr (.inr ⟨n,hn,k+j,by omega,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩))
        clear ho
        revert o
        by_cases ret : retained q n <;>
          by_cases le : (q.entry n).expires ≤ expiry q (winner q (n+1)) <;>
          simp [visit,ret,le,Within]
        all_goals first | exact rd 4 4 (by decide) | exact ⟨rd 4 4 (by decide),rd 152 8 (by decide)⟩
      · exact ih (by omega) o v
  have tail : ∀ o ∈ dispatch b s q, Within (Readable s q) (changed s q) o := by
    cases hit : selected q <;> simp [dispatch,hit,Within]
    · exact fun j hj => .inl (.inr ⟨j,hj,rfl⟩)
    · exact ⟨fun j hj => .inl (.inr ⟨j,hj,rfl⟩),fun j hj => .inr (.inr (.inl ⟨j,by omega,rfl⟩)),
        fun j hj => .inl (.inl ⟨j,by omega,rfl⟩)⟩
  have post : ∀ o ∈ afterCall b s, Within (Readable s q) (changed s q) o := by
    simp [afterCall,Within]
    exact fun j hj => .inr (.inl ⟨j,hj,rfl⟩)
  intro o ho
  simp only [events,before,List.mem_append] at ho
  rcases ho with (((a|a)|a)|a)|a
  · exact head o a
  · exact body _ (Nat.le_refl _) o a
  · exact tail o a
  · exact h.safe o a
  · exact post o a

theorem bound (h : Resume b s t q) :
    (events b s q).length ≤ 13*q.count + 6*q.row.count + 32 := by
  have visits (n : Nat) : (scan b s q n).length ≤ 13*n := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      have v : (visit b s q n).length ≤ 13 := by
        unfold visit
        split <;> simp
        split <;> simp
      rw [scan,List.length_append]
      omega
  have v := visits q.count
  have inner := h.bound
  cases hit : selected q <;> simp [events,before,initial,dispatch,hit,afterCall] <;> omega

end Libp2p.PeerEvict.X86_64
