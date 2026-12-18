import Proofs.YamuxEmitARM64Bridge
import Requirements.YamuxEmitARM64Equal
import Proofs.YamuxEmitARM64Timing
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem childCost {v : Invocation} {x y : State}
    (h : Child v x y) : ChildBound v x := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · change 14 ≤ 64
    decide
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.ARM64.equal.termination _ _ _ entry
    exact cost

theorem childTrace {v : Invocation} {x y u w : State}
    (h : Child v x u) (k : Child v y w) : SameChildTrace v x y := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨⟨_,l1,sp1,_,a1,b1,c1,d1⟩,left,_⟩ := h
  obtain ⟨⟨_,l2,sp2,_,a2,b2,c2,d2⟩,right,_⟩ := k
  have first := a1.trans a2.symm
  have secondArg := b1.trans b2.symm
  have sp := sp1.trans sp2.symm
  have linkEq := l1.trans l2.symm
  cases j <;> simp only [SameChildTrace,Loaded] at left right ⊢
  · obtain ⟨x3,x4⟩ := d1 _ rfl
    obtain ⟨y3,y4⟩ := d2 _ rfl
    have third := c1.trans c2.symm
    have fourth := x3.trans y3.symm
    have fifth := x4.trans y4.symm
    obtain ⟨_,_,_,_,trace⟩ := YamuxHeader.ARM64.equal.publicTrace _ _ _ left right
      (by intro reg hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl <;> assumption) linkEq
    exact trace
  · have dest := c1.trans c2.symm
    obtain ⟨_,_,_,_,trace⟩ := ChunkTake.ARM64.equal.publicTrace _ _ _ _ left right
      first secondArg sp dest
    exact trace

end Libp2p.YamuxEmit.ARM64
