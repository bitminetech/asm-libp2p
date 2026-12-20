import Proofs.RpcSubARM64Notify
import Models.RpcSubARM64Announce
import Proofs.RpcSubARM64Invoke1
import Proofs.RpcSubAppend

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem announce (e : Boundary c s) (env : NotifyEnvironment c s)
    (ix : Nat) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+612)) (flag : t.readReg64 .x7 = f.subscribe)
    (safe : Untouched c.a s.mem t.mem) (p0 : Payload c.a c.frame t.mem f ix) :
    ∃ a y u, Segment c.base t (prepareNote c) a ∧ NotifyRun c f a y ∧
      Segment c.base y (overflowEvents c) u ∧
      if PeerTopic.fits (notification c.a.q f) then
        At c s u (c.base+640) ∧ Payload c.a c.frame u.mem f ix ∧
        Ready c.a s.mem u.mem ∧ Untouched c.a (appended c.a f s.mem) u.mem
      else At c s u (c.base+956) ∧ u.readReg64 .x0 = 1#64 ∧ Untouched c.a s.mem u.mem := by
  have ok := validEvent e.geometry b lim
  have small : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  obtain ⟨v,rv,hv,mv,v0,v1,v2⟩ := notifyArgs e h flag
  obtain ⟨a,ra,ha,site,ua,ba⟩ := toNotify e hv v0 v1 v2
  have sa : Untouched c.a s.mem a.mem := by
    apply Untouched.trans _ ua
    rw [mv]
    exact safe.trans ((workspace e).write _ 56 (by decide) (by decide) (by decide) _)
  have pa : Payload c.a c.frame a.mem f ix := by
    refine Payload.keep ?_ small (stay e ba 48 424 (by decide))
    rw [mv]
    exact p0.withFlag small
  have arg : a.mem.read64 (c.frame+56) = f.subscribe := by
    refine (shield e ba 56 ⟨56,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change v.mem.read64 (c.frame+56) = _
    rw [mv,RandomBlock.store_load]
  obtain ⟨data,bytes⟩ := notifyFields e.geometry (initialData e) sa pa arg
  obtain ⟨y,ry,hy,ret,my⟩ := notifyCall e env ha site ok data bytes
  rw [PeerTopic.statusEq] at ret
  by_cases fit : PeerTopic.fits (notification c.a.q f)
  · rw [if_pos fit] at ret
    obtain ⟨u,ru,hu,mu⟩ := overflowNo e hy ret rfl
    refine ⟨a,y,u,rv.append ra,ry,ru,?_⟩
    rw [if_pos fit,mu,my]
    have keep := eventOutside ok c.a.actions a.mem
    refine ⟨hu,pa.keep small (stay e ?_ 48 424 (by decide)),?_,sa.appending f⟩
    · exact fun x hx => keep x (fun k => hx (.inr (.inr k)))
    · exact fun x hx away => (keep x away).trans (sa x hx)
  rw [if_neg fit] at ret
  obtain ⟨u,ru,hu,mu,st⟩ := overflowYes e hy ret (by decide)
  refine ⟨a,y,u,rv.append ra,ry,ru,?_⟩
  rw [if_neg fit,mu,my,PeerTopic.reference,if_neg fit]
  exact ⟨hu,st.trans ret,sa⟩

end Libp2p.RpcSub.ARM64
