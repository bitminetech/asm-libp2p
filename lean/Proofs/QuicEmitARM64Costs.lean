import Requirements.QuicEmitARM64Equal
import Proofs.QuicEmitARM64Verified
import Proofs.QuicEmitARM64Timing
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem childCost {v : Invocation} {x y : State}
    (h : Child v x y) : ChildBound v x := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · simp only [QReset.ARM64.fullTrace, QReset.ARM64.setupTrace, QReset.ARM64.leafTrace, QReset.ARM64.returnTrace, QEvent.ARM64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [QEvent.ARM64.callTrace, QEvent.ARM64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [StreamHandle.ARM64.fullTrace, StreamHandle.ARM64.setupTrace, StreamHandle.ARM64.leafTrace, StreamHandle.ARM64.returnTrace,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [ShellRoom.ARM64.callTrace, ShellRoom.ARM64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.ARM64.equal.termination _ _ _ entry
    exact cost

theorem childTrace {v : Invocation} {x y u w : State}
    (h : Child v x u) (k : Child v y w) : SameChildTrace v x y := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨⟨_,l1,sp1,_,a1,b1,c1⟩,left,_⟩ := h
  obtain ⟨⟨_,l2,sp2,_,a2,b2,c2⟩,right,_⟩ := k
  have first := a1.trans a2.symm
  have secondArg := b1.trans b2.symm
  have sp := sp1.trans sp2.symm
  have linkEq := l1.trans l2.symm
  cases j <;> simp only [SameChildTrace,Loaded] at left right ⊢
  · obtain ⟨_,_,_,_,trace⟩ := QReset.ARM64.equal.publicTrace _ _ _ _ _ left right
      first secondArg sp rfl
    exact trace
  · have dest := (c1 _ rfl).trans (c2 _ rfl).symm
    obtain ⟨_,_,_,_,trace⟩ := QEvent.ARM64.equal.publicTrace _ _ _ _ _ left right
      first secondArg dest rfl rfl rfl
    exact trace
  · have dest := (c1 _ rfl).trans (c2 _ rfl).symm
    obtain ⟨_,_,_,_,trace⟩ := StreamHandle.ARM64.equal.publicTrace _ _ _ _ _ left right
      first secondArg dest sp
    exact trace
  · obtain ⟨_,_,_,_,trace⟩ := ShellRoom.ARM64.equal.publicTrace _ _ _ left.1 right.1
      first secondArg linkEq
    exact trace
  · have dest := (c1 _ rfl).trans (c2 _ rfl).symm
    obtain ⟨_,_,_,_,trace⟩ := ChunkTake.ARM64.equal.publicTrace _ _ _ _ left right
      first secondArg sp dest
    exact trace

end Libp2p.QuicEmit.ARM64
