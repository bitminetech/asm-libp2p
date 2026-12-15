import Proofs.IdxDelX86_64Sides
namespace Libp2p.IdxDel.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem choosePath (e : Boundary r b s q) {i k : Nat} {x : Entry}
    (hk : k < i) (hi : i < q.slots) (inv : Frame (b+150) s q (word (pos q k)) (word (pos q i)) t ∧
      t.regs.r9 = word (home q x))
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (decideTrace b (pos q k) (pos q i) (home q x)) u ∧ u.mem = t.mem ∧
      (if crosses q.slots (pos q k) (pos q i) (home q x) then
        Frame (b+177) s q (word (pos q k)) (word (pos q i)) u
       else Frame (b+138) s q (word (pos q k)) (word (pos q i)) u) := by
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
        exact ⟨u,path,mu,ready⟩
      · simp only [if_neg p,l,c2,and_false,if_false]
        obtain ⟨u,path,ready,mu⟩ := side4 e hh hj ho c0 c1 c2 inv st
        exact ⟨u,path,mu,ready⟩
  · have p : pos q k ≤ pos q i := by omega
    by_cases c1 : pos q k < home q x
    · have l : ¬ home q x ≤ pos q k := by omega
      by_cases c2 : pos q i < home q x
      · simp only [if_pos p,l,c2,or_true,if_true]
        obtain ⟨u,path,ready,mu⟩ := side1 e hh hj ho c0 c1 c2 inv st
        exact ⟨u,path,mu,ready⟩
      · simp only [if_pos p,l,c2,or_self,if_false]
        obtain ⟨u,path,ready,mu⟩ := side2 e hh hj ho c0 c1 c2 inv st
        obtain ⟨w,next,final,mw⟩ := jump50 e ready (by rwa [mu])
        have trace := path.append next
        simp only [decideTrace,if_pos p,if_neg l,if_neg c2]
        exact ⟨w,by simpa only [stayPrefix,jump50Trace,stayTrace,List.append_assoc] using trace,mw.trans mu,final⟩
    · have l : home q x ≤ pos q k := by omega
      simp only [if_pos p,l,true_or,if_true]
      obtain ⟨u,path,ready,mu⟩ := side0 e hh hj ho c0 c1 inv st
      exact ⟨u,path,mu,ready⟩

end Libp2p.IdxDel.X86_64
