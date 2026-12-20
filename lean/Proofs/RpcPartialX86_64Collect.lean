import Proofs.RpcPartialX86_64Prepare
import Proofs.RpcPartialX86_64Branch1
import Proofs.RpcPartialX86_64Branch2
import Proofs.RpcPartialX86_64Capture

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem collect (e : Boundary rights c s) {pos : Nat} {f : Fields} {r : PbNext.Response}
    (h : At c s t (c.base+266)) (slots : Contents c.a.q c.frame (view t.mem) pos f)
    (ans : ResponseAt c.frame (view t.mem) r)
    (valid : pos+r.next.toNat ≤ c.a.q.bytes.length)
    (positive : r.key &&& 7 = 2 → 0 < r.value.toNat) :
    ∃ u, Segment rights c.base t (advanceEvents c ++ updateEvents c r) u ∧ At c s u (c.base+183) ∧
      Untouched c.a (view t.mem) (view u.mem) ∧
      Contents c.a.q c.frame (view u.mem) (pos+r.next.toNat) (update f pos r) := by
  obtain ⟨a,ra,ha,ma,off,wire⟩ := advanceField e _ h slots.offset slots.remain ans.step ans.wire
  have step := slots.advance ans valid
  change (view a.mem) = moved c.frame (view t.mem) c.a.q pos r at ma
  dsimp only at step
  rw [← ma] at step
  have safe : Untouched c.a (view t.mem) (view a.mem) := by
    rw [ma,moved]
    exact (((workspace e).write _ 64 (by decide) (by decide) (by decide) _).trans ((workspace e).write _ 56 (by decide) (by decide) (by decide) _))
  by_cases bytes : r.key &&& 7 = 2
  case neg =>
    obtain ⟨u,ru,hu,mu⟩ := scalarYes e ha wire bytes
    simp only [updateEvents,if_pos bytes,update,if_neg bytes,List.append_nil]
    refine ⟨u,ra.append ru,hu,?_,?_⟩
    · rw [mu]; exact safe
    · rw [mu]; exact step.1
  obtain ⟨b,rb,hb,mb,cur⟩ := scalarNo e ha wire bytes
  rw [← mb] at step safe
  obtain ⟨d,rd,hd,md,ptr,field,len⟩ :=
    bytesField e _ hb (cur.trans off) step.2.1 step.2.2.1 step.2.2.2
  rw [← md] at step safe
  simp only [advanceEvents,updateEvents,if_neg (show ¬(r.key &&& 7 ≠ 2) from fun ne => ne bytes),update,if_pos bytes]
  by_cases k1 : r.key >>> 3 = 1
  · obtain ⟨b,rt,ht,mt,pt,lt⟩ := isTopicYes e hd field k1
    obtain ⟨w,rw',hw,mw⟩ := captureTopic e ht (pt.trans ptr) (lt.trans len)
    obtain ⟨u,ru,hu,mu⟩ := topicDoneYes e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simpa only [if_pos k1,List.append_assoc] using ((((ra.append rb).append rd).append rt).append rw').append ru
    · rw [mu,mw,mt]
      exact ((safe.trans ((workspace e).write _ 120 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 128 (by decide) (by decide) (by decide) _))
    · rw [mu,mw,mt,if_pos k1]
      exact step.1.topicAt pos r.value r.length (positive bytes)
  simp only [if_neg k1]
  obtain ⟨d1,r1,h1,m1,p1,f1,l1⟩ := isTopicNo e hd field k1
  rw [← m1] at step safe
  have ptr := p1.trans ptr
  have field := f1.trans field
  have len := l1.trans len
  by_cases k2 : r.key >>> 3 = 2
  · obtain ⟨b,rt,ht,mt,pt,lt⟩ := isGroupYes e h1 field k2
    obtain ⟨w,rw',hw,mw⟩ := captureGroup e ht (pt.trans ptr) (lt.trans len)
    obtain ⟨u,ru,hu,mu⟩ := groupDoneYes e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simpa only [if_pos k2,List.append_assoc] using (((((ra.append rb).append rd).append r1).append rt).append rw').append ru
    · rw [mu,mw,mt]
      exact ((safe.trans ((workspace e).write _ 72 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 80 (by decide) (by decide) (by decide) _))
    · rw [mu,mw,mt,if_pos k2]
      exact step.1.groupAt pos r.value r.length (positive bytes)
  simp only [if_neg k2]
  obtain ⟨d2,r2,h2,m2,p2,f2,l2⟩ := isGroupNo e h1 field k2
  rw [← m2] at step safe
  have ptr := p2.trans ptr
  have field := f2.trans field
  have len := l2.trans len
  by_cases k3 : r.key >>> 3 = 3
  · obtain ⟨b,rt,ht,mt,pt,lt⟩ := isMessageYes e h2 field k3
    obtain ⟨w,rw',hw,mw⟩ := captureMessage e ht (pt.trans ptr) (lt.trans len)
    obtain ⟨u,ru,hu,mu⟩ := messageDoneYes e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simpa only [if_pos k3,List.append_assoc] using ((((((ra.append rb).append rd).append r1).append r2).append rt).append rw').append ru
    · rw [mu,mw,mt]
      exact ((safe.trans ((workspace e).write _ 88 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _))
    · rw [mu,mw,mt,if_pos k3]
      exact step.1.messageAt pos r.value r.length (positive bytes)
  simp only [if_neg k3]
  obtain ⟨d3,r3,h3,m3,p3,f3,l3⟩ := isMessageNo e h2 field k3
  rw [← m3] at step safe
  have ptr := p3.trans ptr
  have field := f3.trans field
  have len := l3.trans len
  by_cases k4 : r.key >>> 3 = 4
  · obtain ⟨b,rt,ht,mt,pt,lt⟩ := unknownNo e h3 field k4
    obtain ⟨w,rw',hw,mw⟩ := captureMetadata e ht (pt.trans ptr) (lt.trans len)
    obtain ⟨u,ru,hu,mu⟩ := metadataDoneYes e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simpa only [if_pos k4,List.append_assoc] using (((((((ra.append rb).append rd).append r1).append r2).append r3).append rt).append rw').append ru
    · rw [mu,mw,mt]
      exact ((safe.trans ((workspace e).write _ 104 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 112 (by decide) (by decide) (by decide) _))
    · rw [mu,mw,mt,if_pos k4]
      exact step.1.metadataAt pos r.value r.length (positive bytes)
  simp only [if_neg k4]
  obtain ⟨u,ru,hu,mu⟩ := unknownYes e h3 field k4
  refine ⟨u,?_,hu,?_,?_⟩
  · simpa only [List.append_assoc,List.append_nil] using (((((ra.append rb).append rd).append r1).append r2).append r3).append ru
  · rw [mu];exact safe
  · rw [mu];exact step.1

end Libp2p.RpcPartial.X86_64
