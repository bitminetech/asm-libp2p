import Proofs.PeerDownRISCV64Verified
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem withTrace {d : Checkpoints} {xs ys : DropTrace} {plan other : Plan}
    (run : Execution p c s xs plan d u) (nested : Nested p c plan d)
    (run' : GossipPeerDown.RISCV64.Execution p c.gossip d.gossipIn ys other t) :
    Execution p c s ys other d u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,unique⟩ := GossipPeerDown.RISCV64.verified nested.1
  have eq := (unique _ _ _ run').trans (unique _ _ _ run.2.1).symm
  rw [eq] at run'
  exact ⟨run.1,run',run.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro p q c s t e g
  obtain ⟨_,_,d,u,run1,value1,_,_,nested1,_⟩ := verified e
  obtain ⟨_,_,f,v,run2,value2,_,_,nested2,_⟩ := verified g
  obtain ⟨xs,plan,_,_,child1,child2⟩ :=
    GossipPeerDown.RISCV64.publicTrace _ _ _ _ _ nested1.1 nested2.1
  refine ⟨xs,plan,d,f,u,v,withTrace run1 nested1 child1,withTrace run2 nested2 child2,?_,?_,?_⟩
  · rfl
  · intro room
    rw [jobMatch value1 room,jobMatch value2 room]
    exact ⟨rfl,rfl⟩
  · intro _;rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    intro p c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,value⟩
  have abiClaim : ABIClaim := by
    intro p c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,abi⟩
  have memory : MemoryClaim := by
    intro p c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,safe,nested⟩
  have term : TerminationClaim := by
    intro p c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,bound,uniq⟩
  have disclosure : DisclosureClaim := by
    intro p c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,value,safe⟩
  have effects : EffectsClaim := by
    intro p c s e
    obtain ⟨xs,plan,d,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,d,u,run,abi,value⟩
  exact ⟨ref,abiClaim,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,GossipPeerDown.RISCV64.equal.timing,ActionReserve.RISCV64.equal.timing,
      Copy.RISCV64.equal.timing,PeerRelease.RISCV64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal


end Libp2p.PeerDown.RISCV64
