import Proofs.PeerDownARM64Determined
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


theorem verified (e : Boundary c s) :
    ∃ xs plan d u, Execution c s xs plan d u ∧ Value c s d u ∧
      ScoreMeshLeave.ARM64.ABI s u ∧ Same c s u.mem ∧ Nested c plan d ∧
      Bounded c xs plan d ∧
      ∀ ys other f v, Execution c s ys other f v → v = u := by
  obtain ⟨a,leadRun,entered⟩ := start e
  have entry := gossipEntry e entered
  obtain ⟨xs,plan,b,run,post,abiG,sameG,nestedG,boundG,_⟩ := GossipPeerDown.ARM64.verified entry
  obtain ⟨hb,delta,slots⟩ := resume e entered abiG sameG
  obtain ⟨m,r,w,v,j,t,actionRun,actionEntry,actionValue,ht,slotsT,dt⟩ :=
    notify e hb delta slots
  obtain ⟨l,k,y,z,u,closeRun,closeEntry,closeValue,abi,safe⟩ :=
    closePeer e ht dt slotsT
  let d : Checkpoints := ⟨a,b,m,r,w,v,j,t,l,k,y,z⟩
  have execution : Execution c s xs plan d u := ⟨leadRun,run,actionRun,closeRun⟩
  have value : Value c s d u :=
    ⟨entered.memory,entered.flags,post,actionValue,closeValue⟩
  have nested : Nested c plan d := ⟨entry,nestedG,actionEntry,closeEntry⟩
  exact ⟨xs,plan,d,u,execution,value,abi,safe,nested,bounded e value nested boundG,
    fun _ _ _ _ other => determined e execution nested other⟩


end Libp2p.PeerDown.ARM64
