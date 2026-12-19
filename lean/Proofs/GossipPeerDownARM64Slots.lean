import Proofs.PromiseDropPeerARM64Equal
import Proofs.GossipPeerDownARM64Enter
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
set_option maxHeartbeats 700000

theorem slot0 (e : Boundary c s) :
    peek (spill6 c s) (c.frame) = s.readReg64 .x29 := by
  rw [spill6,loadStore (m:=spill5 c s) (x:=c.frame+56) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+48) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+24) (y:=c.frame) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+8) (y:=c.frame) e (.inl (.inr (.inl rfl))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill0,loadStore (m:=s.mem) (x:=c.frame) (y:=c.frame) e (.inl (.inl rfl)) (.inl (.inl rfl)),writeView,if_pos rfl]

theorem slot8 (e : Boundary c s) :
    peek (spill6 c s) (c.frame+8) = c.caller := by
  rw [spill6,loadStore (m:=spill5 c s) (x:=c.frame+56) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+48) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill1,loadStore (m:=spill0 c s) (x:=c.frame+8) (y:=c.frame+8) e (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))),writeView,if_pos rfl]

theorem slot24 (e : Boundary c s) :
    peek (spill6 c s) (c.frame+24) = c.a.time := by
  rw [spill6,loadStore (m:=spill5 c s) (x:=c.frame+56) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+48) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill2,loadStore (m:=spill1 c s) (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inl rfl)))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_pos rfl]

theorem slot32 (e : Boundary c s) :
    peek (spill6 c s) (c.frame+32) = c.a.scoring := by
  rw [spill6,loadStore (m:=spill5 c s) (x:=c.frame+56) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+48) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill3,loadStore (m:=spill2 c s) (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inl rfl))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]

theorem slot40 (e : Boundary c s) :
    peek (spill6 c s) (c.frame+40) = word c.a.q.rows.length := by
  rw [spill6,loadStore (m:=spill5 c s) (x:=c.frame+56) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+48) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill4,loadStore (m:=spill3 c s) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]

theorem slot48 (e : Boundary c s) :
    peek (spill6 c s) (c.frame+48) = c.a.cell := by
  rw [spill6,loadStore (m:=spill5 c s) (x:=c.frame+56) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [spill5,loadStore (m:=spill4 c s) (x:=c.frame+48) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_pos rfl]

theorem slot56 (e : Boundary c s) :
    peek (spill6 c s) (c.frame+56) = c.a.topic := by
  rw [spill6,loadStore (m:=spill5 c s) (x:=c.frame+56) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_pos rfl]

theorem initial (e : Boundary c s) (h : Entered c s t) :
    Slots c s t.mem c.a.cell c.a.topic (word c.a.q.rows.length) := by
  rw [h.memory]
  exact ⟨slot0 e,slot8 e,slot24 e,slot32 e,slot40 e,slot48 e,slot56 e⟩

theorem dropEntry (e : Boundary c s) (h : Entered c s t) :
    PromiseDropPeer.ARM64.Entry (c.base-4176) t c.a.q.extent c.a.q.promiseOffset := by
  refine e.dropEnvironment t (same h.held.stable) h.ip h.held.live h.stack h.link h.state h.request ?_ ?_
  · rw [h.memory]
    exact (keepData e (local6 e) (c.a.state+1440) (.inr (.inl rfl))).trans e.inputs.header
  · rw [h.state,h.request]
    exact e.geometry.promiseLayout

open PromiseDropPeer (capacity record)
open PromiseDropPeer.ARM64 (sweep)

theorem sweepStable (e : Boundary c s) (h : Stable c.owned s.mem m)
    (src : Memory) (key a : Word) (n : Nat)
    (rows : ∀ j < n, c.a.promise (record a j)) :
    Stable c.owned s.mem (sweep src key a n m) := by
  induction n generalizing a m with
  | zero => exact h
  | succ n ih =>
    have first := rows 0 (by omega)
    rw [PromiseDropPeer.ARM64.record_zero] at first
    rw [sweep]
    apply ih
    · split
      · exact storeStable (m:=m) (x:=a) e h (.inr (.inl first)) PromiseDropPeer.vacant
      · exact h
    · intro j hj
      change c.a.promise (record (a+56) j)
      rw [PromiseDropPeer.ARM64.shift_row]
      exact rows (j+1) (by omega)

theorem sweepKeep (e : Boundary c s) (src : Memory) (k : Word)
    (ok : c.readable x) (no : ¬c.a.promise x) :
    peek (sweep src k c.a.table capacity m) x = peek m x := by
  apply PromiseDropPeer.ARM64.sweep_read src m k c.a.table x capacity
  intro j hj a b hit
  have row : c.a.promise (record c.a.table j) := ⟨j,hj,rfl⟩
  exact e.isolated _ (.inr (.inl row)) _ ok (fun eq => no (eq ▸ row))
    _ ⟨a.val,a.isLt,rfl⟩ ⟨b.val,b.isLt,hit⟩

end Libp2p.GossipPeerDown.ARM64
