import Proofs.RpcMsgX86_64Prepare
import Proofs.RpcMsgX86_64Branch1
import Proofs.RpcMsgX86_64Branch2
import Proofs.RpcMsgX86_64Capture

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem collect (e : Boundary rights c s) {pos : Nat} {f : Fields} {r : PbNext.Response}
    (h : At c s t (c.base+208)) (slots : Contents c.a.q c.frame (view t.mem) pos f)
    (ans : ResponseAt c.frame (view t.mem) r)
    (valid : pos+r.next.toNat ≤ c.a.q.bytes.length)
    (positive : r.key &&& 7 = 2 → 0 < r.value.toNat) :
    ∃ u, Segment rights c.base t (advanceEvents c ++ updateEvents c r) u ∧ At c s u (c.base+125) ∧
      Untouched c.a (view t.mem) (view u.mem) ∧
      Contents c.a.q c.frame (view u.mem) (pos+r.next.toNat) (update f pos r) := by
  obtain ⟨a,ra,ha,ma,off⟩ := advanceField e h slots.offset slots.remain ans.step
  have step := slots.advance ans valid
  change (view a.mem) = moved c.frame (view t.mem) c.a.q pos r at ma
  dsimp only at step
  rw [← ma] at step
  have safe : Untouched c.a (view t.mem) (view a.mem) := by
    rw [ma,moved]
    exact (((workspace e).write _ 64 (by decide) (by decide) (by decide) _).trans ((workspace e).write _ 56 (by decide) (by decide) (by decide) _))
  obtain ⟨b,rb,hb,mb,ptr,key,wire,value⟩ := fieldData e _ _ _ ha off step.2.1 step.2.2.1 step.2.2.2.1
  rw [← mb] at step safe
  simp only [advanceEvents,updateEvents,update]
  by_cases topic : r.key >>> 3 = 4
  · obtain ⟨d,rd,hd,md,pt,wd,vd⟩ := optionsNo e hb key topic
    rw [← md] at step safe
    simp only [if_pos topic]
    by_cases bytes : r.key &&& 7 = 2
    · obtain ⟨j,rj,hj,mj,pj,vj⟩ := wrongWireNo e hd (wd.trans wire) bytes
      rw [← mj] at step safe
      obtain ⟨k,rk,hk,mk⟩ := captureTopic e hj (pj.trans (pt.trans ptr)) (vj.trans (vd.trans value)) step.2.2.2.2
      obtain ⟨u,ru,hu,mu⟩ := topicDoneYes e hk
      refine ⟨u,?_,hu,?_,?_⟩
      · simpa only [if_pos bytes,List.append_assoc] using ((((ra.append rb).append rd).append rj).append rk).append ru
      · rw [mu,mk]; exact ((safe.trans ((workspace e).write _ 120 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 128 (by decide) (by decide) (by decide) _))
      · rw [mu,mk,if_pos bytes]
        exact step.1.topicAt pos r.value r.length (positive bytes)
    obtain ⟨u,ru,hu,mu⟩ := wrongWireYes e hd (wd.trans wire) bytes
    simp only [if_neg bytes,List.append_nil]
    refine ⟨u,?_,hu,by rw [mu]; exact safe,by rw [mu]; exact step.1⟩
    exact (ra.append rb).append (rd.append ru)
  obtain ⟨d,rd,hd,md,pt,kd,wd,vd⟩ := optionsYes e hb key topic
  rw [← md] at step safe
  simp only [if_neg topic]
  by_cases data : r.key >>> 3 = 2
  · obtain ⟨g,rg,hg,mg,pg,wg,vg⟩ := signingNo e hd (kd.trans key) data
    rw [← mg] at step safe
    simp only [if_pos data]
    by_cases bytes : r.key &&& 7 = 2
    · obtain ⟨j,rj,hj,mj,pj,vj⟩ := wrongDataNo e hg (wg.trans (wd.trans wire)) bytes
      rw [← mj] at step safe
      obtain ⟨k,rk,hk,mk⟩ := captureData e hj (pj.trans (pg.trans (pt.trans ptr)))
        (vj.trans (vg.trans (vd.trans value))) step.2.2.2.2
      obtain ⟨u,ru,hu,mu⟩ := dataDoneYes e hk
      refine ⟨u,?_,hu,?_,?_⟩
      · simpa only [if_pos bytes,List.append_assoc] using (((((ra.append rb).append rd).append rg).append rj).append rk).append ru
      · rw [mu,mk]; exact ((safe.trans ((workspace e).write _ 72 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 80 (by decide) (by decide) (by decide) _))
      · rw [mu,mk,if_pos bytes]
        exact step.1.payloadAt pos r.value r.length (positive bytes)
    obtain ⟨u,ru,hu,mu⟩ := wrongDataYes e hg (wg.trans (wd.trans wire)) bytes
    simp only [if_neg bytes,List.append_nil]
    refine ⟨u,?_,hu,by rw [mu]; exact safe,by rw [mu]; exact step.1⟩
    exact (ra.append rb).append (rd.append (rg.append ru))
  obtain ⟨g,rg,hg,mg,kg⟩ := signingYes e hd (kd.trans key) data
  rw [← mg] at step safe
  simp only [if_neg data]
  by_cases ext : (7 : Word) ≤ (r.key >>> 3)
  · obtain ⟨u,ru,hu,mu⟩ := extensionYes e hg (kg.trans (kd.trans key)) ext
    simp only [if_pos ext,List.append_nil]
    exact ⟨u,(ra.append rb).append (rd.append (rg.append ru)),hu,by rw [mu];exact safe,by rw [mu];exact step.1⟩
  obtain ⟨j,rj,hj,mj⟩ := extensionNo e hg (kg.trans (kd.trans key)) (by simpa only [BitVec.not_le] using ext)
  rw [← mj] at step safe
  obtain ⟨k,rk,hk,mk⟩ := markSigning e hj
  obtain ⟨u,ru,hu,mu⟩ := signDoneYes e hk
  refine ⟨u,?_,hu,?_,?_⟩
  · simpa only [if_neg ext,List.append_assoc] using (((((ra.append rb).append rd).append rg).append rj).append rk).append ru
  · rw [mu,mk];exact (safe.trans ((workspace e).write _ 88 (by decide) (by decide) (by decide) _))
  · rw [mu,mk,if_neg ext];exact step.1.signingAt _

end Libp2p.RpcMsg.X86_64
