import Proofs.RpcPartialX86_64Search
import Proofs.RpcPartialX86_64Delivery
import Proofs.RpcPartialX86_64Branch4
import Models.RpcPartialX86_64DeliveryPath
import Proofs.RpcPartialPayload

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem readFlags (e : Boundary rights c s) (ix : Nat) (hi : ix < c.a.q.entries.length)
    (h : At c s t (c.base+605)) (ix4 : t.regs.r8 = word ix)
    (safe : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ u, Segment rights c.base t (flagEvents c ix) u ∧ At c s u (c.base+700) ∧
      (view u.mem) = (view t.mem).write64 (c.frame+136) ((c.a.q.peerFlags ix >>> 3) &&& 3) ∧
      u.regs.r9 = (c.a.q.topicFlags ix &&& 4) := by
  have first := Args.firstWord (a:=c.a) (p:=c.a.input) (n:=24) (by simp [Args.buffers]) (by decide)
  have tab := e.geometry.atHeader 1352 (by decide)
  have sub := e.geometry.atHeader 1360 (by decide)
  have input := initialData e
  obtain ⟨v,rv,hv,mv,v0,v4,v5⟩ := subscription e h ix4
    first ((safe.wordAt first).trans input.peer) tab ((safe.wordAt tab).trans input.entries)
    sub ((safe.wordAt sub).trans input.subscriptions)
  have ptr := peerRow e.geometry ix hi
  rw [subscriptionPtr] at v5
  obtain ⟨w,rw0,hw,mw,w0,w4⟩ := saveFlags e ix hv v0 v4 v5 ptr
    (by rw [mv]; exact (safe.wordAt ptr).trans (input.peerFlags _ hi))
  have sw : Untouched c.a (view s.mem) (view w.mem) := by rw [mw,mv];exact safe.trans ((workspace e).write _ 136 (by decide) (by decide) (by decide) _)
  have table := e.geometry.atHeader 1344 (by decide)
  obtain ⟨y,ry,hy,my,y4⟩ := topicRow e hw w0 w4 table ((sw.wordAt table).trans input.table)
  have row := topicRowRead e.geometry ix hi
  rw [topicPtr] at y4
  obtain ⟨u,ru,hu,mu,u5⟩ := topicMask e ix hy y4 row
    (by rw [my];exact (sw.wordAt row).trans (input.topicFlags _ hi))
  exact ⟨u,((rv.append rw0).append ry).append ru,hu,by rw [mu,my,mw,mv],u5⟩

theorem filterMessage (e : Boundary rights c s) (h : At c s t (c.base+591)) (safe : Untouched c.a (view s.mem) (view t.mem))
    (value : (view t.mem).read64 (c.frame+464) = index c.a.q f) :
    ∃ u, Segment rights c.base t (filterEvents c f) u ∧ At c s u (c.base+718) ∧
      (view u.mem) = filtered c.frame c.a.q f (view t.mem) ∧ Untouched c.a (view s.mem) (view u.mem) := by
  obtain ⟨v,rv,hv,mv,v4⟩ := getIndex e h value
  by_cases miss : index c.a.q f = -1
  · obtain ⟨w,rw0,hw,mw⟩ := missingYes e hv v4 miss
    obtain ⟨u,ru,hu,mu⟩ := discard e hw
    refine ⟨u,?_,hu,?_,?_⟩
    · simp only [filterEvents,if_pos miss]
      exact (rv.append rw0).append ru
    · rw [mu,mw,mv,filtered,if_pos miss,if_pos (show dropMsg c.a.q f from .inl miss)];rfl
    · rw [mu,mw,mv];exact safe.trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _)
  obtain ⟨w,rw0,hw,mw,w4⟩ := missingNo e hv v4 miss
  have sw : Untouched c.a (view s.mem) (view w.mem) := by rw [mw,mv];exact safe
  have ix : word (index c.a.q f).toNat = index c.a.q f := by simp [word]
  obtain ⟨y,ry,hy,my,y5⟩ := readFlags e _ (index_limit miss) hw (by rw [ix];exact w4.trans v4) sw
  by_cases drop : c.a.q.topicFlags (index c.a.q f).toNat &&& 4 = 0
  · obtain ⟨d,rd,hd,md⟩ := wantedNo e hy y5 drop
    obtain ⟨u,ru,hu,mu⟩ := discard e hd
    refine ⟨u,?_,hu,?_,?_⟩
    · simp only [filterEvents,if_neg miss,if_pos drop]
      exact (rv.append rw0).append ((ry.append rd).append ru)
    · rw [mu,md,my,mw,mv,filtered,if_neg miss,if_pos (show dropMsg c.a.q f from .inr drop),flags,if_neg miss];rfl
    · rw [mu,md,my];exact (sw.trans ((workspace e).write _ 136 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _)
  obtain ⟨u,ru,hu,mu⟩ := wantedYes e hy y5 drop
  refine ⟨u,?_,hu,?_,?_⟩
  · simp only [filterEvents,if_neg miss,if_neg drop,List.append_nil]
    exact (rv.append rw0).append (ry.append ru)
  · rw [mu,my,mw,mv,filtered,if_neg miss,if_neg (show ¬dropMsg c.a.q f from fun h => h.elim miss drop),
      flags,if_neg miss]
  · rw [mu,my];exact sw.trans ((workspace e).write _ 136 (by decide) (by decide) (by decide) _)

theorem delivery (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (group : f.group.start ≠ 0) (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+591)) (safe : Untouched c.a (view s.mem) (view t.mem)) (data : Contents c.a.q c.frame (view t.mem) pos f) (name : AtBytes (view t.mem) (c.frame+208) (topic c.a.q f))
    (value : (view t.mem).read64 (c.frame+464) = index c.a.q f) :
    ∃ u, Segment rights c.base t (deliveryEvents c f) u ∧ Untouched c.a (view s.mem) (view u.mem) ∧
      if publish c.a.q f then At c s u (c.base+741) ∧ Payload c.a.q c.frame (view u.mem) f else At c s u (c.base+994) := by
  obtain ⟨v,rv,hv,mv,sv⟩ := filterMessage e h safe value
  have fields : Payload c.a.q c.frame (view v.mem) f := by rw [mv];exact payloadOf b group lim data name
  obtain ⟨w,rw0,hw,mw,w4⟩ := remaining e hv fields.xlen fields.mlen
  have eq : publish c.a.q f = true ↔ word f.metadata.size ||| word (selectedMsg c.a.q f).size ≠ 0 := by
    rw [Ne,bodyNonempty e.geometry b]
    simp only [publish,decide_eq_true_eq,positive,lim,selectedMsg]
    by_cases empty : f.metadata.size = 0 <;> simp [empty,group]
  by_cases ok : publish c.a.q f = true
  · obtain ⟨u,ru,hu,mu⟩ := nothingLeftNo e hw w4 (eq.mp ok)
    refine ⟨u,(rv.append rw0).append ru,?_,?_⟩
    · rw [mu,mw];exact sv
    · rw [if_pos ok,mu,mw];exact ⟨hu,fields⟩
  obtain ⟨u,ru,hu,mu⟩ := nothingLeftYes e hw w4 (Classical.byContradiction (fun ne => ok (eq.mpr ne)))
  exact ⟨u,(rv.append rw0).append ru,by rw [mu,mw];exact sv,by rw [if_neg ok];exact hu⟩

end Libp2p.RpcPartial.X86_64
