import Proofs.PeerDownARM64Verified
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem withTrace {d : Checkpoints} {xs ys : DropTrace} {plan other : Plan}
    (run : Execution c s xs plan d u) (nested : Nested c plan d)
    (run' : GossipPeerDown.ARM64.Execution c.gossip d.gossipIn ys other t) :
    Execution c s ys other d u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,unique⟩ := GossipPeerDown.ARM64.verified nested.1
  have eq := (unique _ _ _ run').trans (unique _ _ _ run.2.1).symm
  rw [eq] at run'
  exact ⟨run.1,run',run.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro c s t e g
  obtain ⟨_,_,d,u,run1,value1,_,_,nested1,_⟩ := verified e
  obtain ⟨_,_,f,v,run2,value2,_,_,nested2,_⟩ := verified g
  obtain ⟨xs,plan,_,_,child1,child2⟩ :=
    GossipPeerDown.ARM64.publicTrace _ _ _ nested1.1 nested2.1
  refine ⟨xs,plan,d,f,u,v,withTrace run1 nested1 child1,withTrace run2 nested2 child2,?_,?_,?_⟩
  · obtain ⟨entry1,⟨arg1,src1⟩,_⟩ := nested1.2.2.1
    obtain ⟨entry2,⟨arg2,src2⟩,_⟩ := nested2.2.2.1
    obtain ⟨_,_,_,_,eq⟩ := ActionReserve.ARM64.equal.publicTrace _ _ _ _ _ entry1 entry2
      ⟨rfl,rfl,rfl,rfl⟩ (arg1.trans arg2.symm) (src1.trans src2.symm)
    exact eq
  · intro room
    obtain ⟨entry1,⟨arg1,src1,dst1⟩⟩ := nested1.2.2.1.2.2 room
    obtain ⟨entry2,⟨arg2,src2,dst2⟩⟩ := nested2.2.2.1.2.2 room
    obtain ⟨_,_,_,_,eq⟩ := Copy.ARM64.equal.publicTrace _ _ _ _ _ _ _ entry1 entry2
      ((jobMatch value1 room).trans (jobMatch value2 room).symm)
      (arg1.trans arg2.symm) (src1.trans src2.symm) (dst1.trans dst2.symm)
    exact eq
  · intro no
    obtain ⟨entry1,⟨arg1,src1,dst1⟩⟩ := nested1.2.2.2 no
    obtain ⟨entry2,⟨arg2,src2,dst2⟩⟩ := nested2.2.2.2 no
    obtain ⟨_,_,_,_,eq⟩ := PeerRelease.ARM64.equal.publicTrace _ _ _ _ _ entry1 entry2
      rfl (arg1.trans arg2.symm) (src1.trans src2.symm) (dst1.trans dst2.symm)
    exact eq

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    intro c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,value⟩
  have abiClaim : ABIClaim := by
    intro c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,abi⟩
  have memory : MemoryClaim := by
    intro c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,safe,nested⟩
  have term : TerminationClaim := by
    intro c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,bound,uniq⟩
  have disclosure : DisclosureClaim := by
    intro c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,value,safe⟩
  have effects : EffectsClaim := by
    intro c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,abi,value⟩
  exact ⟨ref,abiClaim,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,GossipPeerDown.ARM64.equal.timing,ActionReserve.ARM64.equal.timing,
      Copy.ARM64.equal.timing,PeerRelease.ARM64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal


end Libp2p.PeerDown.ARM64
