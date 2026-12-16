import Proofs.ScoreDuplicateX86_64Finish
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem pendingFinish (e : Boundary r b s q) (pend : q.status = 0)
    (d : Live s t (b+160)) (mem : t.mem = saved s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r5 : t.regs.r8 = word q.peer) (r6 : t.regs.r9 = packed q) :
    ∃ v, Chain r b s q t v (remember q) ∧ Done s v q := by
  have no : ¬accept q := by simp [accept,pend]
  have ok : ¬penalize q := by simp [penalize,pend]
  obtain ⟨u,a,l,m,p,x,y,z⟩ := newPeer e d mem r1 r3 r5 r6 pend
  unfold remember
  by_cases hit : member q = 0
  case neg =>
    rw [if_neg hit]
    rw [if_neg (show member q ≠ 0#64 from hit)] at l
    obtain ⟨v,rest,done⟩ := unchanged e l m (fun h => hit h.2.1) no ok
    exact ⟨v,⟨u,a,rest⟩,done⟩
  rw [if_pos hit]
  rw [if_pos (show member q = 0#64 from hit)] at l
  obtain ⟨v,a',l',m',x',y',z',k⟩ := hasSpace e l m p x y z
  by_cases free : q.entries.length < 12
  case neg =>
    rw [if_neg free]
    rw [if_pos (Nat.le_of_not_lt free)] at l'
    obtain ⟨w,rest,done⟩ := unchanged e l' m' (fun h => free h.2.2) no ok
    exact ⟨w,⟨u,a,v,a',rest⟩,done⟩
  rw [if_pos free]
  rw [if_neg (Nat.not_le_of_gt free)] at l'
  obtain ⟨w,bp,ll,mm⟩ := appendSlot e l' m' x' y' z' k free
  have recd : record q := ⟨pend,hit,free⟩
  obtain ⟨f,rest,done⟩ := finishLocal e ll no ok (by rw [if_pos recd]; exact mm)
  exact ⟨f,⟨u,a,v,a',w,bp,rest⟩,done⟩

theorem judgeFinish (e : Boundary r b s q) (np : q.status ≠ 0)
    (d : Live s t (b+37)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r1 : arg t = arg s) (r3 : t.regs.rcx = seenAddr (ptr s) q) (r4 : t.regs.rdx = q.status) (r5 : t.regs.r8 = word q.peer) (r6 : t.regs.r9 = packed q) :
    ∃ v, Chain r b s q t v (judged q) ∧ Done s v q := by
  have nr : ¬record q := fun h => np h.1
  obtain ⟨u,a,l,m,p,src,x,y,z,k⟩ := checkInvalid e d mem r0 r1 r3 r4 r5 r6
  unfold judged
  by_cases bad : q.status = 2
  · rw [if_pos bad]
    rw [if_pos (show q.status = 2#64 from bad)] at l
    obtain ⟨v,rest,done⟩ := invalidFinish e bad l m p z k
    exact ⟨v,⟨u,a,rest⟩,done⟩
  rw [if_neg bad]
  rw [if_neg (show q.status ≠ 2#64 from bad)] at l
  obtain ⟨v,a',l',m',p',src',x',z',k'⟩ := checkValid e l m p src x y z k
  by_cases valid : q.status = 1
  case neg =>
    rw [if_neg valid]
    rw [if_neg (show q.status ≠ 1#64 from valid)] at l'
    obtain ⟨w,rest,done⟩ := unchanged e l' m' nr (fun h => valid h.1) bad
    exact ⟨w,⟨u,a,v,a',rest⟩,done⟩
  rw [if_pos valid,timed]
  rw [if_pos (show q.status = 1#64 from valid)] at l'
  obtain ⟨w,bp,ll,mm,pp,zz,kk⟩ := inWindow e l' m' p' src' x' z' k'
  by_cases inside : q.now - q.validated ≤ q.window
  · rw [if_pos inside]
    rw [BitVec.le_def,BitVec.toNat_sub] at inside
    rw [if_neg (Nat.not_lt_of_ge inside)] at ll
    obtain ⟨f,rest,done⟩ := deliverFinish e ⟨valid,by rwa [BitVec.le_def,BitVec.toNat_sub]⟩ ll mm pp zz kk
    exact ⟨f,⟨u,a,v,a',w,bp,rest⟩,done⟩
  rw [if_neg inside]
  have no : ¬accept q := fun h => inside h.2
  rw [BitVec.le_def,BitVec.toNat_sub] at inside
  rw [if_pos (Nat.lt_of_not_ge inside)] at ll
  obtain ⟨f,rest,done⟩ := unchanged e ll mm nr no bad
  exact ⟨f,⟨u,a,v,a',w,bp,rest⟩,done⟩

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ ABI s t ∧ Agrees s t q ∧ Footprint s t q := by
  obtain ⟨u,a,l,m,p,src,x⟩ := start e
  obtain ⟨v,d,ll,mm,pp,ar,xx,y,z,k⟩ := readEntry e l m p src x
  unfold Run route
  by_cases pend : q.status = 0
  · rw [if_pos pend]
    rw [if_pos (show q.status = 0#64 from pend)] at ll
    obtain ⟨f,rest,done⟩ := pendingFinish e pend ll mm ar xx z k
    exact ⟨f,⟨u,a,v,d,rest⟩,done⟩
  rw [if_neg pend]
  rw [if_neg (show q.status ≠ 0#64 from pend)] at ll
  obtain ⟨f,rest,done⟩ := judgeFinish e pend ll mm pp ar xx y z k
  exact ⟨f,⟨u,a,v,d,rest⟩,done⟩

end Libp2p.ScoreDuplicate.X86_64
