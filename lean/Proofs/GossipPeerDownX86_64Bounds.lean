import Requirements.GossipPeerDownX86_64Equal
import Proofs.GossipPeerDownX86_64Loop
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000


variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem rowBound (h : Nested c plan cell topic row) : rowSteps c plan cell topic row ≤ 85 := by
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
    scanSteps c plan cell topic rs ≤ 6 + 85 * rs.length := by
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

end Libp2p.GossipPeerDown.X86_64
