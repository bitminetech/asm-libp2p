import Proofs.ScoreDuplicateRISCV64Finish
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem pendingFinish (e : Boundary c p s) (pend : c.q.status = 0) (l : Live c p s t 40)
    (h : Ready s t) (m : t.mem = (spills c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (a : t.regs.get? .x11 = some c.request) (x : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (z : t.regs.get? .x15 = some (word c.q.peer)) (k : t.regs.get? .x16 = some (packed c.q)) :
    Complete c p s t (remember c) := by
  have no : ¬accept c.q := by simp [accept,pend]
  have ok : ¬penalize c.q := by simp [penalize,pend]
  obtain ⟨u,b,lu,r,mu,sp',a',x',z',k'⟩ := newPeer e pend l h m sp a x z k
  unfold remember
  by_cases hit : member c.q = 0
  case neg =>
    rw [if_neg hit]
    rw [if_pos (show member c.q ≠ 0#64 from hit)] at lu
    exact (unchanged e lu r sp' mu (fun h => hit h.2.1) no ok).code b
  rw [if_pos hit]
  rw [if_neg (not_not_intro (show member c.q = 0#64 from hit))] at lu
  obtain ⟨v,d,lv,r',mv,sp2,x2,z2,k2,n⟩ := hasSpace e lu r mu sp' a' x' z' k'
  by_cases free : c.q.entries.length < 12
  case neg =>
    rw [if_neg free]
    rw [if_pos (Nat.le_of_not_lt free)] at lv
    exact ((unchanged e lv r' sp2 mv (fun h => free h.2.2) no ok).code d).code b
  rw [if_pos free]
  rw [if_neg (Nat.not_le_of_gt free)] at lv
  obtain ⟨w,bp,lw,sp3,fp,mw⟩ := appendSlot e free lv r' mv sp2 x2 z2 k2 n
  have recd : record c.q := ⟨pend,hit,free⟩
  have last : Complete c p s w (finish c) := by
    apply close e lw sp3 ((appendRest e free).same mw)
    · have same := ((spillChange e).widen (Q:=c.scratch) (fun _ a => .inl a)).score c
      unfold result reference at same ⊢
      rw [if_pos recd,if_pos recd] at same
      rw [if_pos recd]
      exact same.same mw
    · rw [nextFlags,if_neg (not_or.mpr ⟨no,ok⟩)]
      exact fp
  exact ((last.code bp).code d).code b

theorem judgeFinish (e : Boundary c p s) (np : c.q.status ≠ 0)
    (l : Live c p s t 10) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (a : t.regs.get? .x11 = some c.request) (x : t.regs.get? .x13 = some (seenAddr c.state c.q))
    (y : t.regs.get? .x14 = some c.q.status) (z : t.regs.get? .x15 = some (word c.q.peer))
    (k : t.regs.get? .x16 = some (packed c.q)) : Complete c p s t (judged c) := by
  have nr : ¬record c.q := fun h => np h.1
  obtain ⟨u,b,lu,r,mu,d,p0,src,x1,y1,z1,k1⟩ := checkInvalid e l armed mem sp st a x y z k
  unfold judged
  by_cases bad : c.q.status = 2
  · rw [if_pos bad]
    rw [if_pos (show c.q.status = 2#64 from bad)] at lu
    exact (invalidFinish e bad lu r mu d p0 z1 k1).code b
  rw [if_neg bad]
  rw [if_neg (show c.q.status ≠ 2#64 from bad)] at lu
  obtain ⟨v,g,lv,r',mv,d',p',src',x2,z2,k2⟩ := checkValid e lu r mu d p0 src x1 y1 z1 k1
  by_cases valid : c.q.status = 1
  case neg =>
    rw [if_neg valid]
    rw [if_pos (show c.q.status ≠ 1#64 from valid)] at lv
    exact ((unchanged e lv r' d' mv nr (fun h => valid h.1) bad).code g).code b
  rw [if_pos valid,timed]
  rw [if_neg (not_not_intro (show c.q.status = 1#64 from valid))] at lv
  obtain ⟨w,bp,lw,rw',mw,dw,pp,zz,kk⟩ := inWindow e lv r' mv d' p' src' x2 z2 k2
  by_cases inside : c.q.now - c.q.validated ≤ c.q.window
  · rw [if_pos inside]
    rw [if_neg (Nat.not_lt_of_ge (BitVec.le_def.mp inside))] at lw
    exact (((deliveryFinish e ⟨valid,inside⟩ lw rw' mw dw pp zz kk).code bp).code g).code b
  rw [if_neg inside]
  have no : ¬accept c.q := fun h => inside h.2
  rw [BitVec.le_def] at inside
  rw [if_pos (Nat.lt_of_not_ge inside)] at lw
  exact (((unchanged e lw rw' dw mw nr no bad).code bp).code g).code b

theorem verified (e : Boundary c p s) : Complete c p s s (route c) := by
  obtain ⟨u,b,l,r,m,d,st,a,x⟩ := start e
  obtain ⟨v,g,ll,rr,mm,dd,pp,ar,xx,y,z,k⟩ := readEntry e l r m d st a x
  unfold route
  by_cases pend : c.q.status = 0
  · rw [if_pos pend]
    rw [if_pos (show c.q.status = 0#64 from pend)] at ll
    exact ((pendingFinish e pend ll rr mm dd ar xx z k).code g).code b
  rw [if_neg pend]
  rw [if_neg (show c.q.status ≠ 0#64 from pend)] at ll
  exact ((judgeFinish e pend ll rr mm dd pp ar xx y z k).code g).code b

end Libp2p.ScoreDuplicate.RISCV64
