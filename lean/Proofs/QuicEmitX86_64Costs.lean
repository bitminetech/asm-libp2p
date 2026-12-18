import Requirements.QuicEmitX86_64Equal
import Proofs.QuicEmitX86_64Verified
import Proofs.QuicEmitX86_64Timing
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem childCost {r : Rights} {v : Invocation} {x y : Cpu}
    (h : Child r v x y) : ChildBound v x := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · simp only [QReset.X86_64.fullTrace, QReset.X86_64.setupTrace, QReset.X86_64.leafTrace, QReset.X86_64.returnTrace, QEvent.X86_64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [QEvent.X86_64.callTrace, QEvent.X86_64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [StreamHandle.X86_64.trace, StreamHandle.X86_64.setupTrace, StreamHandle.X86_64.leafTrace,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [ShellRoom.X86_64.callTrace, ShellRoom.X86_64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.X86_64.equal.termination _ _ _ _ entry
    exact cost

theorem childTrace {r : Rights} {v : Invocation} {x y u w : Cpu}
    (h : Child r v x u) (k : Child r v y w) : SameChildTrace v x y := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨⟨_,l1,sp1,_,a1,b1,c1⟩,left,_⟩ := h
  obtain ⟨⟨_,l2,sp2,_,a2,b2,c2⟩,right,_⟩ := k
  have first := a1.trans a2.symm
  have secondArg := b1.trans b2.symm
  have sp := sp1.trans sp2.symm
  have linkEq := l1.trans l2.symm
  cases j <;> simp only [SameChildTrace,Loaded] at left right ⊢
  · obtain ⟨_,_,_,_,trace⟩ := QReset.X86_64.equal.publicTrace _ _ _ _ _ left right
      first secondArg sp rfl
    exact trace
  · have dest := (c1 _ rfl).trans (c2 _ rfl).symm
    obtain ⟨_,_,_,_,trace⟩ := QEvent.X86_64.equal.publicTrace _ _ _ _ _ left right
      first secondArg sp dest rfl rfl rfl
    exact trace
  · have dest := (c1 _ rfl).trans (c2 _ rfl).symm
    obtain ⟨_,_,_,_,trace⟩ := StreamHandle.X86_64.equal.publicTrace _ _ _ _ _ left right
      first secondArg dest sp
    exact trace
  · obtain ⟨_,_,_,_,trace⟩ := ShellRoom.X86_64.equal.publicTrace _ _ _ left.1 right.1
      first secondArg sp linkEq
    exact trace
  · have dest := (c1 _ rfl).trans (c2 _ rfl).symm
    obtain ⟨_,_,_,_,trace⟩ := ChunkTake.X86_64.equal.publicTrace _ _ _ _ _ left right
      first secondArg sp dest
    exact trace

end Libp2p.QuicEmit.X86_64
