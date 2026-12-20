import Proofs.RpcMsgRISCV64Fill
import Proofs.RpcMsgRISCV64Write
import Proofs.RpcMsgRISCV64Clear
import Proofs.RpcMsgRISCV64Publish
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

theorem noteAction (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256) (ok : fits c.a.q f)
    (h : At c p s t (c.base+864)) (dt : Details c.a c.frame (view p t) f j seed) :
    ∃ u, Segment c.base c.caller t (deliveryEvents c f) u ∧ At c p s u (c.base+992) ∧
      (view p u) = recordAction c.a f j seed (outputOffset c.a.q f) (view p t) := by
  have fit : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  have count : c.a.editWord (c.a.actions+16) :=
    fun _ hx => .inr (hx.slice (i:=16) (headerSize e.geometry))
  obtain ⟨a,ra,ha,ma⟩ := updateCount e h dt.pending.count count
  have da : Details c.a c.frame (view p a) f j seed := by
    apply retainDetails e fit dt
    rw [ma]
    exact Except.written count _
  obtain ⟨r,rr,hr,mr,r4,r6⟩ := startAction e ha da.pending.dest da.pending.sizeAt
    (actionFirst e.geometry ok) (actionWrite e.geometry ok 8 (by decide))
  have dr : Details c.a c.frame (view p r) f j seed := by
    apply retainDetails e fit da
    rw [mr]
    apply Except.more _ (actionWrite e.geometry ok 8 (by decide))
    exact Except.written (actionFirst e.geometry ok) _
  obtain ⟨w,rw0,hw,mw,w4,w6⟩ := giveHandles e hr r4 r6 dr.pending.ticket
    (actionWrite e.geometry ok 16 (by decide)) dr.pending.owner (actionWrite e.geometry ok 24 (by decide))
  have dw : Details c.a c.frame (view p w) f j seed := by
    apply retainDetails e fit dr
    rw [mw]
    apply Except.more _ (actionWrite e.geometry ok 24 (by decide))
    exact Except.written (actionWrite e.geometry ok 16 (by decide)) _
  obtain ⟨k,rk,hk,mk,k4,k6⟩ := giveBody e _ _ _ hw w4 w6 dw.result
    (actionWrite e.geometry ok 32 (by decide)) dw.pending.length (actionWrite e.geometry ok 40 (by decide))
    dw.pending.topicLen (actionWrite e.geometry ok 48 (by decide))
  have dk : Details c.a c.frame (view p k) f j seed := by
    apply retainDetails e fit dw
    rw [mk]
    apply Except.more _ (actionWrite e.geometry ok 48 (by decide))
    apply Except.more _ (actionWrite e.geometry ok 40 (by decide))
    exact Except.written (actionWrite e.geometry ok 32 (by decide)) _
  obtain ⟨v,rv,hv,mv,v4⟩ := padding e hk k4 k6 (actionPad e.geometry ok)
  have dv : Details c.a c.frame (view p v) f j seed := by
    apply retainDetails e fit dk
    rw [mv]
    exact Except.written (actionPad e.geometry ok) _
  obtain ⟨g,rg,hg,mg,g4,g5,g6⟩ := nameStart e hv v4 dv.pending.topicLen
  have nonempty : topic c.a.q f ≠ [] := by
    intro eq
    rw [←topic_length b,eq,List.length_nil] at positive
    omega
  have stack : ∀ x, covers (c.frame+208) (topic c.a.q f).length x → c.stackBytes x :=
    fun _ hx => inFrame (hx.slice (i:=208) (by omega))
  obtain ⟨u,ru,hu,mu⟩ := publishBytes e (topic c.a.q f) nonempty hg g4 g5 (by rw [topic_length b];exact g6)
    ⟨by rw [mg];exact dv.pending.name,by omega,fun _ hx => .inl (stack _ hx),
      fun _ hx => outsideStack e (actionName e.geometry ok b hx),
      fun x hx hy => e.stackApart x (stack _ hx) (Args.writesData (actionName e.geometry ok b hy))⟩
  refine ⟨_,(((((ra.append rr).append rw0).append rk).append rv).append rg).append ru,hu,?_⟩
  rw [mu,mg,mv,mk,mw,mr,ma,BitVec.add_comm (word (size f)) c.a.dest] <;> rfl

end Libp2p.RpcMsg.RISCV64
