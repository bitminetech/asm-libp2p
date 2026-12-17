import Proofs.StreamFreeRISCV64Retire
import Proofs.StreamFreeRISCV64Next
import Proofs.StreamFreeRISCV64Owner
import Proofs.StreamFreeRISCV64Gossip
import Proofs.StreamFreeRISCV64Return
noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)






theorem unique (a : Run c p s t) (b : Run c p s u) : t = u := by
  obtain ⟨x,y,z,v,w,r,i,_,reset,j,_,rpc,k,_,props,last⟩ := a
  obtain ⟨x',y',z',v',w',r',i',_,reset',j',_,rpc',k',_,props',last'⟩ := b
  cases segment_unique i i' rfl
  cases StreamReset.RISCV64.unique reset reset'
  cases segment_unique j j' rfl
  cases HeapFree.RISCV64.unique rpc rpc'
  cases segment_unique k k' rfl
  cases HeapFree.RISCV64.unique props props'
  exact segment_unique last last' rfl

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Delta p c.owned s t := by
  obtain ⟨x,y,z,u,v,w,a,b,h,i,j,k,f,g,r,l,m,d,sp⟩ := releaseRun e
  obtain ⟨o,seg,lo,mo,do',o2,o10,o11,o12⟩ := restoreRun e l m d sp
  have links : ∃ t, SegmentAt c o (if word (right c.q) = 0 then [] else nextPath c) t ∧
      Live c p s t 34 ∧ t.mem = (unlinked c p s).mem ∧ Delta p c.edits (spills c p s) t ∧
      t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
      t.regs.get? .x11 = some c.request := by
    by_cases skip : word (right c.q) = 0
    · rw [if_pos skip] at lo ⊢
      exact ⟨o,.done _,lo,by rw [unlinked,unlink,if_pos skip];exact mo,do',o2,o10,o11⟩
    · rw [if_neg skip] at lo ⊢
      exact nextRun e lo mo do' skip o2 o10 o11 o12
  obtain ⟨n,nextSeg,ln,mn,dn,n2,n10,n11⟩ := links
  obtain ⟨q,owner,lq,mq,dq,q2,q10,q11,q12,q14⟩ := ownerRun e ln mn dn n2 n10 n11
  have peer : ∃ t, SegmentAt c q (if word (gossip c.q) = 0 then [] else gossipPath c) t ∧
      Live c p s t 72 ∧ t.mem = (result c p s).mem ∧ Delta p c.edits (spills c p s) t ∧
      t.regs.get? .x2 = some c.frame := by
    by_cases skip : word (gossip c.q) = 0
    · rw [if_pos skip] at lq ⊢
      refine ⟨q,.done _,lq,?_,dq,q2⟩
      unfold result reference
      rw [if_pos skip]
      exact mq
    · rw [if_neg skip] at lq ⊢
      exact gossipRun e lq mq dq skip q2 q10 q11 q12 q14
  obtain ⟨o',leave,le,me,de,pe⟩ := peer
  obtain ⟨t,tail,st,pc,stack,ra,zero,mem⟩ := restore e le pe de
  exact ⟨t,⟨x,y,z,u,v,w,a,b,h,i,j,k,f,g,r,(((seg.append nextSeg).append owner).append leave).append tail⟩,
    st,pc,stack,ra,zero,mem.trans me,(ownedChange e de).same mem⟩

end Libp2p.StreamFree.RISCV64
