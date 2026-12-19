import Proofs.PeerDownARM64Prepare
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

theorem actionFrame (e : Boundary c s) (slots : Slots c s t.mem)
    (mem : u.mem = (poke (poke t.mem (c.frame+48) (80)) (c.frame+56) (8))) :
    Stable c.stackBytes t.mem u.mem ∧ Slots c s u.mem ∧
    peek u.mem (c.frame+48) = 80 ∧
    peek u.mem (c.frame+56) = 8 := by
  have d0 := unchanged t.mem c.stackBytes
  have d1 := d0.word (p:=c.frame+48) (v:=80) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d2 := d1.word (p:=c.frame+56) (v:=8) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  refine ⟨mem.symm ▸ d2,⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ,?_ ⟩
  all_goals rw [mem]
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.fp
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke t.mem (c.frame+48) (80))) (x:=c.frame+56) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_pos rfl]

theorem headerBefore (e : Boundary c s)
    (d : Stable (early c) s.mem t.mem) :
    ListHeader c.a (peek t.mem) := by
  have keep (x : Word) (hx : c.a.actionHeader x) :
      peek t.mem x = peek s.mem x := by
    apply MeshRemove.ARM64.kept (x:=x) d
    rintro b ⟨j,hj⟩ edit
    have hit := e.geometry.header x hx b ⟨j.val,j.isLt,hj⟩
    rcases edit with stack | ⟨y,w,byte⟩
    · exact (e.stackApart b stack).2.2 hit
    · exact e.geometry.separate b (e.geometry.gossip.withinState y (GossipPeerDown.changeData w) b byte) hit
  exact ⟨(keep _ (.inl rfl)).trans e.inputs.header.1,
    (keep _ (.inr (.inl rfl))).trans e.inputs.header.2.1,
    (keep _ (.inr (.inr rfl))).trans e.inputs.header.2.2⟩

end Libp2p.PeerDown.ARM64
