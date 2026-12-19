import Proofs.PeerDownX86_64Prepare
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

theorem actionFrame (e : Boundary rights c s) (slots : Slots c s t.mem)
    (mem : u.mem = (poke (poke (poke t.mem (c.frame) (80)) (c.frame+8) (8)) (c.frame-8) (c.base+66))) :
    Stable c.stackBytes t.mem u.mem ∧ Slots c s u.mem ∧
    peek u.mem (c.frame) = 80 ∧
    peek u.mem (c.frame+8) = 8 ∧
    peek u.mem (c.frame-8) = c.base+66 := by
  have d0 := unchanged t.mem c.stackBytes
  have d1 := d0.word (p:=c.frame) (v:=80) (fun b hb =>
    e.slot _ (.inl rfl) b hb)
  have d2 := d1.word (p:=c.frame+8) (v:=8) (fun b hb =>
    e.slot _ (.inr (.inl rfl)) b hb)
  have d3 := d2.word (p:=c.frame-8) (v:=c.base+66) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) b hb)
  refine ⟨mem.symm ▸ d3,⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ,?_ ,?_ ⟩
  all_goals rw [mem]
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.frame+48) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+48) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.frame+56) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+56) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.frame+64) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+64) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.frame+72) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+72) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.stack) e (.inl (.inr (.inl rfl))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.stack) e (.inl (.inl rfl)) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.frame) e (.inl (.inr (.inl rfl))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame) e (.inl (.inl rfl)) (.inl (.inl rfl)),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (80))) (x:=c.frame+8) (y:=c.frame+8) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke t.mem (c.frame) (80)) (c.frame+8) (8))) (x:=c.frame-8) (y:=c.frame-8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))),writeView,if_pos rfl]

theorem headerBefore (e : Boundary rights c s)
    (d : Stable (early c) s.mem t.mem) :
    ListHeader c.a (peek t.mem) := by
  have keep (x : Word) (hx : c.a.actionHeader x) :
      peek t.mem x = peek s.mem x := by
    apply MeshRemove.X86_64.kept (x:=x) d
    rintro b ⟨j,hj⟩ edit
    have hit := e.geometry.header x hx b ⟨j.val,j.isLt,hj⟩
    rcases edit with stack | ⟨y,w,byte⟩
    · exact (e.stackApart b stack).2.2 hit
    · exact e.geometry.separate b (e.geometry.gossip.withinState y (GossipPeerDown.changeData w) b byte) hit
  exact ⟨(keep _ (.inl rfl)).trans e.inputs.header.1,
    (keep _ (.inr (.inl rfl))).trans e.inputs.header.2.1,
    (keep _ (.inr (.inr rfl))).trans e.inputs.header.2.2⟩

end Libp2p.PeerDown.X86_64
