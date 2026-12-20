import Proofs.RpcMsgRISCV64Fill
import Proofs.RpcMsgRISCV64Record
import Proofs.RpcMsgRISCV64Clear
import Proofs.RpcMsgRecords
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


variable {j : Nat} {seed : Word}

theorem noteSlot (e : Boundary c p s) (hj : j < c.a.q.heads.length) (fit : (topic c.a.q f).length ≤ 256)
    (h : At c p s t (c.base+760)) (dt : Details c.a c.frame (view p t) f j seed) :
    ∃ u, Segment c.base c.caller t (pendingEvents c j) u ∧ At c p s u (c.base+864) ∧
      Details c.a c.frame (view p u) f j seed ∧ (view p u) = recordSlot c.a f j seed (outputOffset c.a.q f) (view p t) := by
  obtain ⟨a,ra,ha,ma,a4⟩ := setHeader e h dt.pending.target dt.pending.ticket (slotFirst e.geometry hj)
  have da : Details c.a c.frame (view p a) f j seed := by
    apply retainDetails e fit dt
    rw [ma]
    exact Except.written (slotFirst e.geometry hj) _
  obtain ⟨b,rb,hb,mb,b4⟩ := setOwner e ha a4 e.geometry.input da.peer
    (slotWrite e.geometry hj 8 (by decide)) da.pending.topicId (slotWrite e.geometry hj 16 (by decide))
  have db : Details c.a c.frame (view p b) f j seed := by
    apply retainDetails e fit da
    rw [mb]
    apply Except.more _ (slotWrite e.geometry hj 16 (by decide))
    exact Except.written (slotWrite e.geometry hj 8 (by decide)) _
  obtain ⟨r,rr,hr,mr,r4⟩ := setBody e hb b4 db.result (slotWrite e.geometry hj 24 (by decide))
    db.pending.length (slotWrite e.geometry hj 32 (by decide))
  have dr : Details c.a c.frame (view p r) f j seed := by
    apply retainDetails e fit db
    rw [mr]
    apply Except.more _ (slotWrite e.geometry hj 32 (by decide))
    exact Except.written (slotWrite e.geometry hj 24 (by decide)) _
  obtain ⟨w,rw0,hw,mw,w4⟩ := setTime e hr r4 e.geometry.clock dr.now (slotWrite e.geometry hj 40 (by decide))
  have dw : Details c.a c.frame (view p w) f j seed := by
    apply retainDetails e fit dr
    rw [mw]
    exact Except.written (slotWrite e.geometry hj 40 (by decide)) _
  obtain ⟨k,rk,hk,mk,k4,k5⟩ := eraseFirst e hw w4 (slotWrite e.geometry hj 48 (by decide))
    (slotWrite e.geometry hj 56 (by decide)) (slotWrite e.geometry hj 64 (by decide))
  have dk : Details c.a c.frame (view p k) f j seed := by
    apply retainDetails e fit dw
    rw [mk]
    apply Except.more _ (slotWrite e.geometry hj 64 (by decide))
    apply Except.more _ (slotWrite e.geometry hj 56 (by decide))
    exact Except.written (slotWrite e.geometry hj 48 (by decide)) _
  obtain ⟨u,ru,hu,mu⟩ := eraseLast e hk k4 k5 (slotWrite e.geometry hj 72 (by decide))
    (slotWrite e.geometry hj 80 (by decide)) (slotWrite e.geometry hj 88 (by decide))
  have du : Details c.a c.frame (view p u) f j seed := by
    apply retainDetails e fit dk
    rw [mu]
    apply Except.more _ (slotWrite e.geometry hj 88 (by decide))
    apply Except.more _ (slotWrite e.geometry hj 80 (by decide))
    exact Except.written (slotWrite e.geometry hj 72 (by decide)) _
  refine ⟨_,((((ra.append rb).append rr).append rw0).append rk).append ru,hu,du,?_⟩
  rw [mu,mk,mw,mr,mb,ma] <;> rfl

end Libp2p.RpcMsg.RISCV64
