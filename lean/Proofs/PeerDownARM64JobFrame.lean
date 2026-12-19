import Proofs.PeerDownARM64CopyJob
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

theorem jobFrame (e : Boundary c s) (slots : Slots c s t.mem)
    (mem : u.mem = (poke (poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0)) (c.frame+88) (word c.a.q.id.length))) :
    Stable c.stackBytes t.mem u.mem ∧ Slots c s u.mem ∧
    peek u.mem (c.frame+48) = 0 ∧
    peek u.mem (c.frame+56) = 48 ∧
    peek u.mem (c.frame+64) = 48 ∧
    peek u.mem (c.frame+72) = 0 ∧
    peek u.mem (c.frame+80) = 0 ∧
    peek u.mem (c.frame+88) = word c.a.q.id.length := by
  have d0 := unchanged t.mem c.stackBytes
  have d1 := d0.word (p:=c.frame+48) (v:=0) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d2 := d1.word (p:=c.frame+56) (v:=48) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d3 := d2.word (p:=c.frame+64) (v:=48) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d4 := d3.word (p:=c.frame+72) (v:=0) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d5 := d4.word (p:=c.frame+80) (v:=0) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d6 := d5.word (p:=c.frame+88) (v:=word c.a.q.id.length) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  refine ⟨mem.symm ▸ d6,⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  all_goals rw [mem]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.fp
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame+48) (0))) (x:=c.frame+56) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48))) (x:=c.frame+64) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48))) (x:=c.frame+72) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+80) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0))) (x:=c.frame+80) (y:=c.frame+80) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0))) (x:=c.frame+88) (y:=c.frame+88) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))),writeView,if_pos rfl]

end Libp2p.PeerDown.ARM64
