import Proofs.RpcSubX86_64Prepare
import Proofs.RpcSubX86_64Branch1
import Proofs.RpcSubX86_64Branch2
import Proofs.RpcSubX86_64Capture

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem collect (e : Boundary rights c s) {pos : Nat} {f : Fields} {r : PbNext.Response}
    (h : At c s t (c.base+203)) (slots : Contents c.a.q c.frame (view t.mem) pos f)
    (ans : ResponseAt c.frame (view t.mem) r)
    (valid : pos+r.next.toNat ≤ c.a.q.bytes.length)
    (positive : r.key &&& 7 = 2 → 0 < r.value.toNat) :
    ∃ u, Segment rights c.base t (advanceEvents c ++ updateEvents c r) u ∧ At c s u (c.base+120) ∧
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
  by_cases topic : r.key >>> 3 = 2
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
  obtain ⟨d,rd,hd,md,kd,wd,vd⟩ := optionsYes e hb key topic
  rw [← md] at step safe
  simp only [if_neg topic]
  by_cases scalar : r.key &&& 7 = 0
  case neg =>
    obtain ⟨u,ru,hu,mu⟩ := nonScalarYes e hd (wd.trans wire) scalar
    simp only [if_neg scalar,List.append_nil]
    exact ⟨u,(ra.append rb).append (rd.append ru),hu,by rw [mu]; exact safe,by rw [mu]; exact step.1⟩
  obtain ⟨j,rj,hj,mj,kj,vj⟩ := nonScalarNo e hd (wd.trans wire) scalar
  rw [← mj] at step safe
  simp only [if_pos scalar]
  have front := ((ra.append rb).append rd).append rj
  by_cases sub : r.key >>> 3 = 1
  · obtain ⟨g,rg,hg,mg,vg⟩ := partialOptionNo e hj (kj.trans (kd.trans key)) sub
    rw [← mg] at step safe
    have arg := vg.trans (vj.trans (vd.trans value))
    simp only [if_pos sub]
    by_cases off : r.value = 0
    · obtain ⟨k,rk,hk,mk,vk⟩ := cancelYes e hg arg off
      obtain ⟨w,rw',hw,mw⟩ := captureSub e hk (vk.trans (arg.trans off))
      obtain ⟨u,ru,hu,mu⟩ := subDoneYes e hw
      refine ⟨u,?_,hu,?_,?_⟩
      · simpa only [if_pos off,List.append_nil,List.nil_append,List.append_assoc] using
          (((front.append rg).append rk).append rw').append ru
      · rw [mu,mw,mk]; exact (safe.trans ((workspace e).write _ 72 (by decide) (by decide) (by decide) _))
      · rw [mu,mw,mk,if_pos off];exact step.1.subscribeAt _
    obtain ⟨k,rk,hk,mk⟩ := cancelNo e hg arg off
    obtain ⟨l,rl,hl,ml,one⟩ := setTrue e hk
    obtain ⟨w,rw',hw,mw⟩ := captureSub e hl one
    obtain ⟨u,ru,hu,mu⟩ := subDoneYes e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simpa only [if_neg off,List.append_assoc] using ((((front.append rg).append rk).append rl).append rw').append ru
    · rw [mu,mw,ml,mk];exact (safe.trans ((workspace e).write _ 72 (by decide) (by decide) (by decide) _))
    · rw [mu,mw,ml,mk,if_neg off];exact step.1.subscribeAt _
  simp only [if_neg sub]
  obtain ⟨g,rg,hg,mg,kg,vg⟩ := partialOptionYes e hj (kj.trans (kd.trans key)) sub
  rw [← mg] at step safe
  have arg := vg.trans (vj.trans (vd.trans value))
  by_cases off : r.value = 0
  · obtain ⟨u,ru,hu,mu⟩ := noOptionYes e hg arg off
    refine ⟨u,?_,hu,by rw [mu]; exact safe,by rw [mu,if_pos off]; exact step.1⟩
    simpa only [if_pos off,List.append_nil,List.append_assoc] using (front.append rg).append ru
  obtain ⟨k,rk,hk,mk,kk⟩ := noOptionNo e hg arg off
  rw [← mk] at step safe
  have idn := kk.trans (kg.trans (kj.trans (kd.trans key)))
  have options := (front.append rg).append rk
  simp only [if_neg off]
  by_cases wants : r.key >>> 3 = 3
  · obtain ⟨l,rl,hl,ml⟩ := notRequestNo e hk idn wants
    obtain ⟨w,rw',hw,mw⟩ := captureRequest e hl
    obtain ⟨u,ru,hu,mu⟩ := requestDoneYes e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simpa only [if_pos wants,List.append_assoc] using ((options.append rl).append rw').append ru
    · rw [mu,mw,ml];exact (safe.trans ((workspace e).write _ 80 (by decide) (by decide) (by decide) _))
    · rw [mu,mw,ml,if_pos wants];exact step.1.partialFlagsAt _
  obtain ⟨l,rl,hl,ml,kl⟩ := notRequestYes e hk idn wants
  rw [← ml] at step safe
  simp only [if_neg wants]
  by_cases supported : r.key >>> 3 = 4
  · obtain ⟨v,rv,hv,mv⟩ := otherNo e hl (kl.trans idn) supported
    rw [← mv] at step safe
    obtain ⟨w,rw',hw,mw⟩ := captureSupport e hv step.1.options
    obtain ⟨u,ru,hu,mu⟩ := supportDoneYes e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simpa only [if_pos supported,List.append_assoc] using (((options.append rl).append rv).append rw').append ru
    · rw [mu,mw];exact (safe.trans ((workspace e).write _ 80 (by decide) (by decide) (by decide) _))
    · rw [mu,mw,if_pos supported];exact step.1.partialFlagsAt _
  obtain ⟨u,ru,hu,mu⟩ := otherYes e hl (kl.trans idn) supported
  refine ⟨u,?_,hu,by rw [mu]; exact safe,by rw [mu,if_neg supported]; exact step.1⟩
  simpa only [if_neg supported,List.append_nil,List.append_assoc] using (options.append rl).append ru

end Libp2p.RpcSub.X86_64
