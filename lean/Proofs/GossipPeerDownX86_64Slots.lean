import Proofs.PromiseDropPeerX86_64Equal
import Proofs.GossipPeerDownX86_64Enter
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
set_option maxHeartbeats 700000

theorem slot8 (e : Boundary rights c s) :
    peek (spill5 c s) (c.frame+8) = c.a.time := by
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame-8) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+16) (y:=c.frame+8) e (.inl (.inr (.inl rfl))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill0,loadStore (m:=s.mem) (x:=c.frame+8) (y:=c.frame+8) e (.inl (.inl rfl)) (.inl (.inl rfl)),writeView,if_pos rfl]

theorem slot16 (e : Boundary rights c s) :
    peek (spill5 c s) (c.frame+16) = c.a.scoring := by
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame-8) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+24) (y:=c.frame+16) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+16) (y:=c.frame+16) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))),writeView,if_pos rfl]

theorem slot24 (e : Boundary rights c s) :
    peek (spill5 c s) (c.frame+24) = word c.a.q.rows.length := by
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame-8) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_pos rfl]

theorem slot32 (e : Boundary rights c s) :
    peek (spill5 c s) (c.frame+32) = c.a.cell := by
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame-8) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]

theorem slot40 (e : Boundary rights c s) :
    peek (spill5 c s) (c.frame+40) = c.a.topic := by
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame-8) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]

theorem slotM8 (e : Boundary rights c s) :
    peek (spill5 c s) (c.frame-8) = c.base+63 := by
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame-8) (y:=c.frame-8) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))),writeView,if_pos rfl]

theorem slotret (e : Boundary rights c s) :
    peek (spill5 c s) (c.stack) = c.caller := by
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame-8) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.stack) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+24) (y:=c.stack) e (.inl (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+16) (y:=c.stack) e (.inl (.inr (.inl rfl))) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill0,loadStore (m:=s.mem) (x:=c.frame+8) (y:=c.stack) e (.inl (.inl rfl)) (.inr (.inr (.inr rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [← e.sp]; exact e.link

theorem initial (e : Boundary rights c s) (h : Entered c s t) :
    Slots c s t.mem c.a.cell c.a.topic (word c.a.q.rows.length) := by
  rw [h.memory]
  exact ⟨slotret e,slot8 e,slot16 e,slot24 e,slot32 e,slot40 e⟩

theorem dropEntry (e : Boundary rights c s) (h : Entered c s t) :
    PromiseDropPeer.X86_64.Boundary (dropRights rights) (c.base-4112) t c.a.q.extent c.a.q.promiseOffset := by
  refine e.dropEnvironment t (same h.held.stable) h.ip h.held.live h.stack ?_ h.state h.request ?_ ?_
  · unfold ret
    rw [h.stack,h.memory]
    exact slotM8 e
  · rw [h.memory]
    exact (keepData e (local5 e) (c.a.state+1440) (.inr (.inl rfl))).trans e.inputs.header
  · rw [h.state,h.request]
    exact e.geometry.promiseLayout

open PromiseDropPeer (capacity record)
open PromiseDropPeer.X86_64 (sweep)

theorem sweepStable (e : Boundary rights c s) (h : Stable c.owned s.mem m)
    (src : Mem) (key a : Word) (n : Nat)
    (rows : ∀ j < n, c.a.promise (record a j)) :
    Stable c.owned s.mem (sweep src key a n m) := by
  induction n generalizing a m with
  | zero => exact h
  | succ n ih =>
    have first := rows 0 (by omega)
    rw [PromiseDropPeer.X86_64.record_zero] at first
    rw [sweep]
    apply ih
    · split
      · exact storeStable (m:=m) (x:=a) e h (.inr (.inl first)) PromiseDropPeer.vacant
      · exact h
    · intro j hj
      change c.a.promise (record (a+56) j)
      rw [PromiseDropPeer.X86_64.shift_row]
      exact rows (j+1) (by omega)

theorem sweepKeep (e : Boundary rights c s) (src : Mem) (k : Word)
    (ok : c.readable x) (no : ¬c.a.promise x) :
    peek (sweep src k c.a.table capacity m) x = peek m x := by
  apply PromiseDropPeer.X86_64.sweep_read src m k c.a.table x capacity
  intro j hj a b hit
  have row : c.a.promise (record c.a.table j) := ⟨j,hj,rfl⟩
  exact e.isolated _ (.inr (.inl row)) _ ok (fun eq => no (eq ▸ row))
    _ ⟨a.val,a.isLt,rfl⟩ ⟨b.val,b.isLt,hit⟩

end Libp2p.GossipPeerDown.X86_64
