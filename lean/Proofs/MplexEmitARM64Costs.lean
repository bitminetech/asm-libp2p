import Proofs.MplexHeaderARM64Equal
import Proofs.ChunkTakeARM64Equal
import Requirements.MplexEmitARM64Equal
import Proofs.MplexEmitARM64Timing
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

attribute [local instance] placement

theorem childCost {v : Invocation} {x y : State}
    (h : Child v x y) : ChildBound v x := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · obtain ⟨_,_,cost,_⟩ := (MplexHeader.ARM64.placement_equal placement).termination _ _ entry
    exact cost
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.ARM64.equal.termination _ _ _ entry
    exact cost

theorem childTrace {v : Invocation} {x y u w : State}
    (h : Child v x u) (k : Child v y w) : SameChildTrace v x y := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨⟨_,l1,sp1,_,a1,b1,c1⟩,px,left,_⟩ := h
  obtain ⟨⟨_,l2,sp2,_,a2,b2,c2⟩,py,right,_⟩ := k
  have first := a1.trans a2.symm
  have secondArg := b1.trans b2.symm
  have sp := sp1.trans sp2.symm
  cases j <;> simp only [SameChildTrace,Loaded] at left right ⊢
  · simp only [packed,Invocation.first] at px py a1 a2
    obtain ⟨_,_,_,_,trace⟩ := (MplexHeader.ARM64.placement_equal placement).publicTrace
      _ _ _ left right first secondArg sp
      (by rw [a1,a2]; exact px.1.trans py.1.symm)
      (by rw [a1,a2]; exact px.2.trans py.2.symm)
    exact trace
  · have dest := (c1 _ _ rfl).trans (c2 _ _ rfl).symm
    obtain ⟨_,_,_,_,trace⟩ := ChunkTake.ARM64.equal.publicTrace _ _ _ _ left right
      first secondArg sp dest
    exact trace

end Libp2p.MplexEmit.ARM64
