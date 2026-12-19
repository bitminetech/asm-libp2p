import Proofs.PeerDownX86_64CopyJob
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

theorem jobFrame (e : Boundary rights c s) (slots : Slots c s t.mem)
    (mem : u.mem = (poke (poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)) (c.frame-8) (c.base+181))) :
    Stable c.stackBytes t.mem u.mem ∧ Slots c s u.mem ∧
    peek u.mem (c.frame) = 0 ∧
    peek u.mem (c.frame+8) = 48 ∧
    peek u.mem (c.frame+16) = 48 ∧
    peek u.mem (c.frame+24) = 0 ∧
    peek u.mem (c.frame+32) = 0 ∧
    peek u.mem (c.frame+40) = word c.a.q.id.length ∧
    peek u.mem (c.frame-8) = c.base+181 := by
  have d0 := unchanged t.mem c.stackBytes
  have d1 := d0.word (p:=c.frame) (v:=0) (fun b hb =>
    e.slot _ (.inl rfl) b hb)
  have d2 := d1.word (p:=c.frame+8) (v:=48) (fun b hb =>
    e.slot _ (.inr (.inl rfl)) b hb)
  have d3 := d2.word (p:=c.frame+16) (v:=48) (fun b hb =>
    e.slot _ (.inr (.inr (.inl rfl))) b hb)
  have d4 := d3.word (p:=c.frame+24) (v:=0) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inl rfl)))) b hb)
  have d5 := d4.word (p:=c.frame+32) (v:=0) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inl rfl))))) b hb)
  have d6 := d5.word (p:=c.frame+40) (v:=word c.a.q.id.length) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) b hb)
  have d7 := d6.word (p:=c.frame-8) (v:=c.base+181) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) b hb)
  refine ⟨mem.symm ▸ d7,⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  all_goals rw [mem]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+48) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+48) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+48) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+56) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+56) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+56) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+64) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+64) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+64) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+64) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+72) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+72) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+72) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame+72) e (.inl (.inl rfl)) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.stack) e (.inl (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (0))) (x:=c.frame+8) (y:=c.stack) e (.inl (.inr (.inl rfl))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.stack) e (.inl (.inl rfl)) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (0))) (x:=c.frame+8) (y:=c.frame) e (.inl (.inr (.inl rfl))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=t.mem) (x:=c.frame) (y:=c.frame) e (.inl (.inl rfl)) (.inl (.inl rfl)),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke t.mem (c.frame) (0))) (x:=c.frame+8) (y:=c.frame+8) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke t.mem (c.frame) (0)) (c.frame+8) (48))) (x:=c.frame+16) (y:=c.frame+16) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48))) (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0))) (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=(poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0))) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=(poke (poke (poke (poke (poke (poke t.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length))) (x:=c.frame-8) (y:=c.frame-8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))),writeView,if_pos rfl]

end Libp2p.PeerDown.X86_64
