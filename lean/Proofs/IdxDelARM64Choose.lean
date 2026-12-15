import Proofs.IdxDelARM64Sides
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem choosePath (e : CallBoundary b s q) {i k : Nat} {x : Entry}
    (hk : k < i) (hi : i < q.slots) (inv : Frame (b+180) s q (word (pos q k)) (word (pos q i)) t ∧
      t.readReg64 .x9 = word (home q x) ∧ t.readReg64 .x8 = word x.index)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (decideTrace b (pos q k) (pos q i) (home q x)) u ∧ u.mem = t.mem ∧
      (if crosses q.slots (pos q k) (pos q i) (home q x) then
        Frame (b+224) s q (word (pos q k)) (word (pos q i)) u ∧ u.readReg64 .x8 = word x.index
       else Frame (b+164) s q (word (pos q k)) (word (pos q i)) u) := by
  simp only [crosses_pos e.valid hk hi x]
  have hh := Nat.le_trans (Nat.le_of_lt (pos_lt e.valid k)) e.valid.upper
  have hj := Nat.le_trans (Nat.le_of_lt (pos_lt e.valid i)) e.valid.upper
  have ho := Nat.le_trans (Nat.le_of_lt (home_lt e.valid x)) e.valid.upper
  by_cases c0 : pos q i < pos q k
  · have p : ¬ pos q k ≤ pos q i := by omega
    by_cases c1 : pos q k < home q x
    · have l : ¬ home q x ≤ pos q k := by omega
      simp only [if_neg p,l,false_and,if_false]
      obtain ⟨u,path,ready,mu⟩ := side3 e hh hj ho c0 c1 inv st
      exact ⟨u,path,mu,ready⟩
    · have l : home q x ≤ pos q k := by omega
      by_cases c2 : pos q i < home q x
      · simp only [if_neg p,l,c2,and_self,if_true]
        obtain ⟨u,path,ready,mu⟩ := side5 e hh hj ho c0 c1 c2 inv st
        exact ⟨u,path,mu.2,ready,mu.1⟩
      · simp only [if_neg p,l,c2,and_false,if_false]
        obtain ⟨u,path,ready,mu⟩ := side4 e hh hj ho c0 c1 c2 inv st
        exact ⟨u,path,mu,ready⟩
  · have p : pos q k ≤ pos q i := by omega
    by_cases c1 : pos q k < home q x
    · have l : ¬ home q x ≤ pos q k := by omega
      by_cases c2 : pos q i < home q x
      · simp only [if_pos p,l,c2,or_true,if_true]
        obtain ⟨u,path,ready,mu⟩ := side1 e hh hj ho c0 c1 c2 inv st
        exact ⟨u,path,mu.2,ready,mu.1⟩
      · simp only [if_pos p,l,c2,or_self,if_false]
        obtain ⟨u,path,ready,mu⟩ := side2 e hh hj ho c0 c1 c2 inv st
        exact ⟨u,path,mu,ready⟩
    · have l : home q x ≤ pos q k := by omega
      simp only [if_pos p,l,true_or,if_true]
      obtain ⟨u,path,ready,mu⟩ := side0 e hh hj ho c0 c1 inv st
      exact ⟨u,path,mu.2,ready,mu.1⟩

end Libp2p.IdxDel.ARM64
