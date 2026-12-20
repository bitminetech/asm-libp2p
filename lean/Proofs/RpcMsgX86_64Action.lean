import Proofs.RpcMsgX86_64Fill
import Proofs.RpcMsgX86_64Write
import Proofs.RpcMsgX86_64Clear
import Proofs.RpcMsgX86_64Publish
import Proofs.RpcMsgRecords

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


variable {j : Nat} {seed : Word}

theorem noteAction (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256) (ok : fits c.a.q f)
    (h : At c s t (c.base+1048)) (dt : Details c.a c.frame (view t.mem) f j seed) :
    ∃ u, Segment rights c.base t (deliveryEvents c f) u ∧ At c s u (c.base+1211) ∧
      (view u.mem) = recordAction c.a f j seed (outputOffset c.a.q f) (view t.mem) := by
  have fit : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  have count : c.a.editWord (c.a.actions+16) :=
    fun _ hx => .inr (hx.slice (i:=16) (headerSize e.geometry))
  obtain ⟨a,ra,ha,ma⟩ := updateCount e h dt.pending.count count
  have da : Details c.a c.frame (view a.mem) f j seed := by
    apply retainDetails e fit dt
    rw [ma]
    exact Except.written count _
  obtain ⟨r,rr,hr,mr,r4,r6⟩ := startAction e ha da.pending.dest da.pending.sizeAt
    (actionFirst e.geometry ok) (actionWrite e.geometry ok 8 (by decide))
  have dr : Details c.a c.frame (view r.mem) f j seed := by
    apply retainDetails e fit da
    rw [mr]
    apply Except.more _ (actionWrite e.geometry ok 8 (by decide))
    exact Except.written (actionFirst e.geometry ok) _
  obtain ⟨w,rw0,hw,mw,w4,w6⟩ := giveHandles e hr r4 r6 dr.pending.ticket
    (actionWrite e.geometry ok 16 (by decide)) dr.pending.owner (actionWrite e.geometry ok 24 (by decide))
  have dw : Details c.a c.frame (view w.mem) f j seed := by
    apply retainDetails e fit dr
    rw [mw]
    apply Except.more _ (actionWrite e.geometry ok 24 (by decide))
    exact Except.written (actionWrite e.geometry ok 16 (by decide)) _
  obtain ⟨k,rk,hk,mk,k4,k6⟩ := giveBody e _ _ _ hw w4 w6 dw.result
    (actionWrite e.geometry ok 32 (by decide)) dw.pending.length (actionWrite e.geometry ok 40 (by decide))
    dw.pending.topicLen (actionWrite e.geometry ok 48 (by decide))
  have dk : Details c.a c.frame (view k.mem) f j seed := by
    apply retainDetails e fit dw
    rw [mk]
    apply Except.more _ (actionWrite e.geometry ok 48 (by decide))
    apply Except.more _ (actionWrite e.geometry ok 40 (by decide))
    exact Except.written (actionWrite e.geometry ok 32 (by decide)) _
  obtain ⟨v,rv,hv,mv,v4⟩ := padding e hk k4 k6 (actionPad e.geometry ok)
  have dv : Details c.a c.frame (view v.mem) f j seed := by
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

end Libp2p.RpcMsg.X86_64
