import Requirements.GossipPeerDownARM64Equal
import Proofs.GossipPeerDownARM64Loop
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

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem rowBound (h : Nested c plan cell topic row) : rowSteps c plan cell topic row ≤ 75 := by
  by_cases on : active row
  · by_cases j : joined row
    · have b := (h on j)
      by_cases rel : released row <;>
        simp [rowSteps,testCount,testUsed,advance,on,testJoined,countEvents,subscriptions,fanouts,testRelease,
          rel,release,j,prepareLeave,reload] <;> omega
    · by_cases rel : released row <;>
        simp [rowSteps,testCount,testUsed,advance,on,testJoined,countEvents,subscriptions,fanouts,testRelease,
          rel,release,j,prepareLeave,reload]
  · simp [rowSteps,testCount,testUsed,advance,on]

theorem stepsBound (rs : List Row) (h : NestedAll c plan cell topic rs) :
    scanSteps c plan cell topic rs ≤ 6 + 75 * rs.length := by
  induction rs generalizing cell topic with
  | nil => simp [scanSteps,testCount,restore]
  | cons r rs ih =>
    rw [NestedAll] at h
    have := ih h.2
    have cost := rowBound h.1
    rw [scanSteps,List.length_cons,Nat.mul_succ]
    omega

theorem totalBound {xs : DropTrace} (bound : xs.length ≤ 8 * PromiseDropPeer.capacity + 8)
    (h : NestedAll c plan c.a.cell c.a.topic c.a.q.rows) : Bounded c xs plan := by
  have steps := stepsBound _ h
  have init : (lead c).length ≤ 15 := by simp [lead]
  unfold Bounded
  omega

end Libp2p.GossipPeerDown.ARM64
