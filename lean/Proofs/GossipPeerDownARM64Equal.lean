import Proofs.GossipPeerDownARM64Complete
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000


variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem publicTrace : PublicTraceClaim := by
  intro c s t e g
  obtain ⟨plan,ok⟩ := uniform c
  obtain ⟨a,pre1,h1⟩ := start e
  obtain ⟨u1,run1,_⟩ := complete e ok pre1 h1
  obtain ⟨b,pre2,h2⟩ := start g
  obtain ⟨u2,run2,_⟩ := complete g ok pre2 h2
  rw [← publicDrop e g h1 h2] at run2
  exact ⟨_,plan,u1,u2,run1,run2⟩

theorem verified (e : Boundary c s) :
    ∃ xs plan u, Execution c s xs plan u ∧
      Value c s u ∧ ScoreMeshLeave.ARM64.ABI s u ∧ Same c s u.mem ∧
      NestedAll c plan c.a.cell c.a.topic c.a.q.rows ∧ Bounded c xs plan ∧
      ∀ ys other v, Execution c s ys other v → v = u := by
  obtain ⟨plan,ok⟩ := uniform c
  obtain ⟨a,pre,h⟩ := start e
  exact ⟨_,plan,complete e ok pre h⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    intro c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,value⟩
  have abiClaim : ABIClaim := by
    intro c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,abi⟩
  have memory : MemoryClaim := by
    intro c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,safe,nested⟩
  have term : TerminationClaim := by
    intro c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,bound,uniq⟩
  have disclosure : DisclosureClaim := by
    intro c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,value,safe⟩
  have effects : EffectsClaim := by
    intro c s e
    obtain ⟨xs,plan,u,run,value,abi,safe,nested,bound,uniq⟩ := verified e
    exact ⟨xs,plan,u,run,abi,value⟩
  exact ⟨ref,abiClaim,memory,term,⟨memory,effects⟩,publicTrace,disclosure,
    ⟨localTiming,PromiseDropPeer.ARM64.equal.timing,MeshRemove.ARM64.equal.timing,publicTrace⟩,effects⟩

#print axioms equal

end Libp2p.GossipPeerDown.ARM64
