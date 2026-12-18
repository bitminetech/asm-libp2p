import Proofs.YamuxEmitX86_64Bridge
import Requirements.YamuxEmitX86_64Equal
import Proofs.YamuxEmitX86_64Timing
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem childCost {r : Rights} {v : Invocation} {x y : Cpu}
    (h : Child r v x y) : ChildBound v x := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · change 14 ≤ 64
    decide
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.X86_64.equal.termination _ _ _ _ entry
    exact cost

theorem childTrace {r : Rights} {v : Invocation} {x y u w : Cpu}
    (h : Child r v x u) (k : Child r v y w) : SameChildTrace v x y := by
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
    obtain ⟨_,_,_,_,trace,_⟩ := YamuxHeader.X86_64.equal.publicTrace _ _ _ _ left right
      (by simp [YamuxHeader.X86_64.inputAddresses,first,secondArg,third,fourth]) fifth sp linkEq
    exact trace
  · have dest := c1.trans c2.symm
    obtain ⟨_,_,_,_,trace⟩ := ChunkTake.X86_64.equal.publicTrace _ _ _ _ _ left right
      first secondArg sp dest
    exact trace

end Libp2p.YamuxEmit.X86_64
