import Proofs.PeerDownX86_64Determined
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


theorem verified (e : Boundary rights c s) :
    ∃ xs plan d u, Execution rights c s xs plan d u ∧ Value c s d u ∧
      ScoreMeshLeave.X86_64.ABI s u ∧ Same c s u.mem ∧ Nested rights c plan d ∧
      Bounded c xs plan d ∧
      ∀ ys other f v, Execution rights c s ys other f v → v = u := by
  obtain ⟨a,leadRun,entered⟩ := start e
  have entry := gossipEntry e entered
  obtain ⟨xs,plan,b,run,post,abiG,sameG,nestedG,boundG,_⟩ := GossipPeerDown.X86_64.verified entry
  obtain ⟨hb,delta,slots⟩ := resume e entered abiG sameG
  obtain ⟨m,r,w,v,j,t,actionRun,actionEntry,actionValue,ht,slotsT,dt⟩ :=
    notify e hb delta slots
  obtain ⟨l,k,y,z,u,closeRun,closeEntry,closeValue,abi,safe⟩ :=
    closePeer e ht dt slotsT
  let d : Checkpoints := ⟨a,b,m,r,w,v,j,t,l,k,y,z⟩
  have execution : Execution rights c s xs plan d u := ⟨leadRun,run,actionRun,closeRun⟩
  have value : Value c s d u :=
    ⟨entered.memory,entered.flags,post,actionValue,closeValue⟩
  have nested : Nested rights c plan d := ⟨entry,nestedG,actionEntry,closeEntry⟩
  exact ⟨xs,plan,d,u,execution,value,abi,safe,nested,bounded e value nested boundG,
    fun _ _ _ _ other => determined e execution nested other⟩


end Libp2p.PeerDown.X86_64
