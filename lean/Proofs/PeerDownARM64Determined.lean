import Proofs.PeerDownARM64Bounds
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


variable {d f : Checkpoints} {plan : Plan} {xs : DropTrace}

theorem jobMatch (value : Value c s d u) (room : ShellEvent.Fits c.a.q.action) :
    Copy.ARM64.readJob d.job = jobWords c.a := by
  have h := value.2.2.2.1.2.2.2.2
  rw [if_pos room] at h
  exact h.2.2.2.2.2.2.1

theorem bounded (e : Boundary c s) (value : Value c s d u)
    (nested : Nested c plan d) (gb : GossipPeerDown.ARM64.Bounded c.gossip xs plan) :
    Bounded c xs plan d := by
  obtain ⟨_,_,⟨entry,_,copy⟩,release⟩ := nested
  refine ⟨localBound,gb,?_,?_,?_⟩
  · obtain ⟨_,_,bound,_⟩ := ActionReserve.ARM64.equal.termination _ _ _ entry
    exact bound
  · intro room
    obtain ⟨_,_,_,_,bound⟩ := Copy.ARM64.equal.termination _ _ _ _ (copy room).1
    rw [jobMatch value room] at bound
    have cnt : (jobWords c.a).count.toNat = c.a.q.id.length :=
      congrArg Copy.Job.count (decodeJob e.geometry)
    rw [cnt] at bound

    omega
  · intro no
    obtain ⟨_,_,bound,_⟩ := PeerRelease.ARM64.equal.termination _ _ _ (release no).1
    exact bound

theorem determined (_e : Boundary c s)
    (one : Execution c s xs plan d u) (nested : Nested c plan d)
    {ys : DropTrace} {other : Plan} (two : Execution c s ys other f t) :
    t = u := by
  obtain ⟨l1,g1,n1,c1⟩ := one
  obtain ⟨l2,g2,n2,c2⟩ := two
  obtain ⟨entry,_,ports,close⟩ := nested
  have eq := segment_unique l1 l2 rfl
  rw [← eq] at g2
  obtain ⟨_,_,_,_,_,_,_,_,_,unique⟩ := GossipPeerDown.ARM64.verified entry
  have same := (unique _ _ _ g1).trans (unique _ _ _ g2).symm
  rw [← same] at n2
  have next := publishUnique ports n1 n2
  rw [← next] at c2
  exact (closeUnique close c1 c2).symm


end Libp2p.PeerDown.ARM64
