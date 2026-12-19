import Proofs.PeerDownX86_64Verified
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem withTrace {d : Checkpoints} {xs ys : DropTrace} {plan other : Plan}
    (run : Execution rights c s xs plan d u) (nested : Nested rights c plan d)
    (run' : GossipPeerDown.X86_64.Execution rights c.gossip d.gossipIn ys other t) :
    Execution rights c s ys other d u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,unique⟩ := GossipPeerDown.X86_64.verified nested.1
  have eq := (unique _ _ _ run').trans (unique _ _ _ run.2.1).symm
  rw [eq] at run'
  exact ⟨run.1,run',run.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro rights c s t e g
  obtain ⟨_,_,d,u,run1,value1,_,_,nested1,_⟩ := verified e
  obtain ⟨_,_,f,v,run2,value2,_,_,nested2,_⟩ := verified g
  obtain ⟨xs,plan,_,_,child1,child2⟩ :=
    GossipPeerDown.X86_64.publicTrace _ _ _ _ nested1.1 nested2.1
  refine ⟨xs,plan,d,f,u,v,withTrace run1 nested1 child1,withTrace run2 nested2 child2,?_,?_,?_⟩
  · obtain ⟨entry1,⟨arg1,src1,sp1⟩,_⟩ := nested1.2.2.1
    obtain ⟨entry2,⟨arg2,src2,sp2⟩,_⟩ := nested2.2.2.1
    obtain ⟨_,_,_,_,eq⟩ := ActionReserve.X86_64.equal.publicTrace _ _ _ _ _ _ entry1 entry2
      ⟨rfl,rfl,rfl,rfl⟩ (arg1.trans arg2.symm) (src1.trans src2.symm) (sp1.trans sp2.symm)
    exact eq
  · intro room
    obtain ⟨entry1,⟨arg1,src1,dst1,sp1⟩⟩ := nested1.2.2.1.2.2 room
    obtain ⟨entry2,⟨arg2,src2,dst2,sp2⟩⟩ := nested2.2.2.1.2.2 room
    obtain ⟨_,_,_,_,eq⟩ := Copy.X86_64.equal.publicTrace _ _ _ _ _ _ _ entry1 entry2
      ((jobMatch value1 room).trans (jobMatch value2 room).symm)
      (arg1.trans arg2.symm) (src1.trans src2.symm) (dst1.trans dst2.symm) (sp1.trans sp2.symm)
    exact eq
  · intro no
    obtain ⟨entry1,⟨arg1,src1,dst1,sp1⟩⟩ := nested1.2.2.2 no
    obtain ⟨entry2,⟨arg2,src2,dst2,sp2⟩⟩ := nested2.2.2.2 no
    obtain ⟨_,_,_,_,eq⟩ := PeerRelease.X86_64.equal.publicTrace _ _ _ _ _ _ entry1 entry2
      rfl (arg1.trans arg2.symm) (src1.trans src2.symm) (dst1.trans dst2.symm) (sp1.trans sp2.symm)
    exact eq

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    intro rights c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,value⟩
  have abiClaim : ABIClaim := by
    intro rights c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,abi⟩
  have memory : MemoryClaim := by
    intro rights c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,safe,nested⟩
  have term : TerminationClaim := by
    intro rights c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,bound,uniq⟩
  have disclosure : DisclosureClaim := by
    intro rights c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,value,safe⟩
  have effects : EffectsClaim := by
    intro rights c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,abi,value⟩
  exact ⟨ref,abiClaim,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,GossipPeerDown.X86_64.equal.timing,ActionReserve.X86_64.equal.timing,
      Copy.X86_64.equal.timing,PeerRelease.X86_64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal


end Libp2p.PeerDown.X86_64
