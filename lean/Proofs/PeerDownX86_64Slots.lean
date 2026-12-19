import Proofs.PeerDownLayout
import Proofs.PeerDownX86_64Enter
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
set_option maxHeartbeats 6000000

theorem initial (e : Boundary rights c s) (h : Entered c s t) :
    Slots c s t.mem ∧ ret t = c.base+36 := by
  unfold ret; change Slots c s t.mem ∧ peek t.mem t.regs.rsp = _; rw [h.stack,h.memory];refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame-8) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+72) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+64) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+56) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill0,loadStore (m:=s.mem) (x:=c.frame+48) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_pos rfl]
  · rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame-8) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+72) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+64) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+56) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_pos rfl]
  · rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame-8) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+72) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+64) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_pos rfl]
  · rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame-8) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+72) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_pos rfl]
  · rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame-8) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+72) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+64) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+56) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [spill0,loadStore (m:=s.mem) (x:=c.frame+48) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    simpa only [ret,e.sp,peek,read] using e.link
  · rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame-8) (y:=c.frame-8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))),writeView,if_pos rfl]

theorem gossipEntry (e : Boundary rights c s) (h : Entered c s t) :
    GossipPeerDown.X86_64.Boundary rights c.gossip t := by
  refine e.gossipEnvironment t (same h.held.stable) h.ip h.held.live h.stack
    (initial e h).2 h.state h.request e.geometry.gossip (prepareGossip e.inputs ?_ ?_)
  all_goals
    intro x hx
    rw [h.memory]
    apply MeshRemove.X86_64.kept (x:=x) (local4 e)
    rintro b ⟨j,hj⟩ hs
  · exact (e.stackApart b hs).1 (e.geometry.gossip.withinState x hx b ⟨j.val,j.isLt,hj⟩)
  · exact (e.stackApart b hs).2.1 (within48 (e.geometry.gossip.withinInput x hx b ⟨j.val,j.isLt,hj⟩))

end Libp2p.PeerDown.X86_64
