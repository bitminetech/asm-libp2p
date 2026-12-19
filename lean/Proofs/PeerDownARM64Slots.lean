import Proofs.PeerDownLayout
import Proofs.PeerDownARM64Enter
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
set_option maxHeartbeats 6000000

theorem initial (e : Boundary c s) (h : Entered c s t) :
    Slots c s t.mem := by
  rw [h.memory]; constructor
  · rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+40) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inl rfl)),writeView,if_neg (by bv_omega)]
    rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+32) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inl rfl)),writeView,if_neg (by bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+24) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inl rfl)),writeView,if_neg (by bv_omega)]
    rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+16) (y:=c.frame) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inl rfl)),writeView,if_neg (by bv_omega)]
    rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+8) (y:=c.frame) e (.inl (.inr (.inl rfl))) (.inl (.inl rfl)),writeView,if_neg (by bv_omega)]
    rw [spill0,loadStore (m:=s.mem) (x:=c.frame) (y:=c.frame) e (.inl (.inl rfl)) (.inl (.inl rfl)),writeView,if_pos rfl]
  · rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+16) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+8) (y:=c.frame+8) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))),writeView,if_pos rfl]
  · rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+40) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+32) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+24) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+16) (y:=c.frame+16) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_pos rfl]
  · rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]
  · rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]
  · rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_pos rfl]

theorem gossipEntry (e : Boundary c s) (h : Entered c s t) :
    GossipPeerDown.ARM64.Boundary c.gossip t := by
  refine e.gossipEnvironment t (same h.held.stable) h.ip h.held.live h.stack
    h.link h.state h.request e.geometry.gossip (prepareGossip e.inputs ?_ ?_)
  all_goals
    intro x hx
    rw [h.memory]
    apply MeshRemove.ARM64.kept (x:=x) (local5 e)
    rintro b ⟨j,hj⟩ hs
  · exact (e.stackApart b hs).1 (e.geometry.gossip.withinState x hx b ⟨j.val,j.isLt,hj⟩)
  · exact (e.stackApart b hs).2.1 (within48 (e.geometry.gossip.withinInput x hx b ⟨j.val,j.isLt,hj⟩))

end Libp2p.PeerDown.ARM64
