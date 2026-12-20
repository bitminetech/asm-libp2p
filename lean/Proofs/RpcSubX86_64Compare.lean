import Proofs.RpcSubX86_64Lookup
import Proofs.RpcSubX86_64Delivery
import Proofs.RpcSubX86_64Branch5
import Models.RpcSubX86_64Comparison
import Proofs.RpcSubPayload

namespace Libp2p.RpcSub.X86_64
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
    (h : At c s t (c.base+641)) (ix4 : t.regs.r8 = word ix)
    (safe : Untouched c.a (view s.mem) (view t.mem)) (data : Contents c.a.q c.frame (view t.mem) pos f) :
    ∃ u, Segment rights c.base t (flagEvents c ix) u ∧ At c s u (c.base+731) ∧
      (view u.mem) = addressed c.a c.frame ix (view t.mem) ∧
      u.regs.r10 = (member c.a.q ix &&& 1) ∧ u.regs.r11 = f.subscribe := by
  have first := Args.firstWord (a:=c.a) (p:=c.a.input) (n:=24) (by simp [Args.buffers]) (by decide)
  have tab := e.geometry.atHeader 1352 (by decide)
  have sub := e.geometry.atHeader 1360 (by decide)
  have input := initialData e
  obtain ⟨v,rv,hv,mv,v0,v4,v5⟩ := subscription e h ix4
    first ((safe.wordAt first).trans input.peer) tab ((safe.wordAt tab).trans input.entries)
    sub ((safe.wordAt sub).trans input.subscriptions)
  have ptr := peerRow e.geometry ix hi
  rw [subscriptionPtr] at v5 mv
  have sv : Untouched c.a (view s.mem) (view v.mem) := by rw [mv];exact safe.trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _)
  have table := e.geometry.atHeader 1344 (by decide)
  obtain ⟨w,rw0,hw,mw,w5⟩ := topicRow e hv v0 v4 v5 table ((sv.wordAt table).trans input.table)
  rw [topicPtr] at mw
  have sw : Untouched c.a (view s.mem) (view w.mem) := by rw [mw];exact sv.trans ((workspace e).write _ 104 (by decide) (by decide) (by decide) _)
  have value := (sw.wordAt ptr).trans (input.membership ix hi).fields.member
  have flag : (view w.mem).read64 (c.frame+72) = f.subscribe := by
    rw [mw,mv,readAt _ c.frame 104 72 _ (by decide) (by decide) (by decide),
      readAt _ c.frame 96 72 _ (by decide) (by decide) (by decide),data.sub]
  obtain ⟨u,ru,hu,mu,u6,u7⟩ := subscribed e ix hw w5 ptr value flag
  exact ⟨u,(rv.append rw0).append ru,hu,by rw [mu,mw,mv];rfl,u6,u7⟩

theorem compareFlags (e : Boundary rights c s) (ix : Nat) (hi : ix < c.a.q.entries.length)
    (lim : (topic c.a.q f).length ≤ 256)
    (h : At c s t (c.base+641)) (ix4 : t.regs.r8 = word ix)
    (safe : Untouched c.a (view s.mem) (view t.mem)) (data : Contents c.a.q c.frame (view t.mem) pos f) (name : AtBytes (view t.mem) (c.frame+208) (topic c.a.q f))
    (size : (view t.mem).read64 (c.frame+192) = word (topic c.a.q f).length) (tag : (view t.mem).read64 (c.frame+200) = Hash.digest (topic c.a.q f))
    (idx : (view t.mem).read64 (c.frame+464) = index c.a.q f) :
    ∃ u, Segment rights c.base t (compareEvents c f ix) u ∧ Untouched c.a (view s.mem) (view u.mem) ∧ Payload c.a c.frame (view u.mem) f ix ∧
      if member c.a.q ix &&& 1 = f.subscribe then
        if f.subscribe = 0 then At c s u (c.base+1146) else At c s u (c.base+974)
      else At c s u (c.base+751) ∧ u.regs.r11 = f.subscribe := by
  obtain ⟨v,rv,hv,mv,old,new⟩ := readFlags e ix hi h ix4 safe data
  have sv : Untouched c.a (view s.mem) (view v.mem) := by rw [mv,addressed];exact (safe.trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 104 (by decide) (by decide) (by decide) _)
  have pv : Payload c.a c.frame (view v.mem) f ix := by rw [mv];exact Payload.make ix lim data name size tag idx
  by_cases same : member c.a.q ix &&& 1 = f.subscribe
  case neg =>
    obtain ⟨u,ru,hu,mu,u7⟩ := transitionYes e hv old new same
    rw [compareEvents,if_neg same,List.append_nil]
    exact ⟨u,rv.append ru,by rw [mu];exact sv,by rw [mu];exact pv,by rw [if_neg same];exact ⟨hu,u7.trans new⟩⟩
  obtain ⟨d,rd,hd,md,d7⟩ := transitionNo e hv old new same
  rw [compareEvents,if_pos same]
  by_cases off : f.subscribe = 0
  · obtain ⟨u,ru,hu,mu⟩ := inactiveYes e hd (d7.trans new) off
    simp only [if_pos same,if_pos off,List.append_nil]
    exact ⟨u,(rv.append rd).append ru,by rw [mu,md];exact sv,by rw [mu,md];exact pv,hu⟩
  obtain ⟨g,rg,hg,mg⟩ := inactiveNo e hd (d7.trans new) off
  obtain ⟨u,ru,hu,mu⟩ := refreshYes e hg
  simp only [if_pos same,if_neg off]
  exact ⟨u,(rv.append rd).append (rg.append ru),by rw [mu,mg,md];exact sv,by rw [mu,mg,md];exact pv,hu⟩

end Libp2p.RpcSub.X86_64
