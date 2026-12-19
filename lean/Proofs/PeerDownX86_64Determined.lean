import Proofs.PeerDownX86_64Bounds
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


variable {d f : Checkpoints} {plan : Plan} {xs : DropTrace}

theorem jobMatch (value : Value c s d u) (room : ShellEvent.Fits c.a.q.action) :
    Copy.X86_64.readJob d.job = jobWords c.a := by
  have h := value.2.2.2.1.2.2.2.2
  rw [if_pos room] at h
  exact h.2.2.2.2.2.2.1

theorem bounded (e : Boundary rights c s) (value : Value c s d u)
    (nested : Nested rights c plan d) (gb : GossipPeerDown.X86_64.Bounded c.gossip xs plan) :
    Bounded c xs plan d := by
  obtain ⟨_,_,⟨entry,_,copy⟩,release⟩ := nested
  refine ⟨localBound,gb,?_,?_,?_⟩
  · obtain ⟨_,_,bound,_⟩ := ActionReserve.X86_64.equal.termination _ _ _ _ entry
    exact bound
  · intro room
    obtain ⟨_,_,_,_,bound⟩ := Copy.X86_64.equal.termination _ _ _ _ (copy room).1
    rw [jobMatch value room] at bound
    have cnt : (jobWords c.a).count.toNat = c.a.q.id.length :=
      congrArg Copy.Job.count (decodeJob e.geometry)
    rw [cnt] at bound

    omega
  · intro no
    obtain ⟨_,_,bound,_⟩ := PeerRelease.X86_64.equal.termination _ _ _ _ (release no).1
    exact bound

theorem determined (_e : Boundary rights c s)
    (one : Execution rights c s xs plan d u) (nested : Nested rights c plan d)
    {ys : DropTrace} {other : Plan} (two : Execution rights c s ys other f t) :
    t = u := by
  obtain ⟨l1,g1,n1,c1⟩ := one
  obtain ⟨l2,g2,n2,c2⟩ := two
  obtain ⟨entry,_,ports,close⟩ := nested
  have eq := segment_unique l1 l2 rfl
  rw [← eq] at g2
  obtain ⟨_,_,_,_,_,_,_,_,_,unique⟩ := GossipPeerDown.X86_64.verified entry
  have same := (unique _ _ _ g1).trans (unique _ _ _ g2).symm
  rw [← same] at n2
  have next := publishUnique ports n1 n2
  rw [← next] at c2
  exact (closeUnique close c1 c2).symm


end Libp2p.PeerDown.X86_64
