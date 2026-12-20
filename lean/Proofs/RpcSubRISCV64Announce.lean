import Proofs.RpcSubRISCV64Notify
import Models.RpcSubRISCV64Announce
import Proofs.RpcSubRISCV64Invoke1
import Proofs.RpcSubAppend
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem announce (e : Boundary c p s) (env : NotifyEnvironment c p s)
    (ix : Nat) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256)
    (h : At c p s t (c.base+564)) (flag : t.regs.get? .x17 = some (f.subscribe))
    (safe : Untouched c.a (view p s) (view p t)) (p0 : Payload c.a c.frame (view p t) f ix) :
    ∃ a y u, Segment c.base c.caller t (prepareNote c) a ∧ NotifyRun c p f a y ∧
      Segment c.base c.caller y (overflowEvents c) u ∧
      if PeerTopic.fits (notification c.a.q f) then
        At c p s u (c.base+588) ∧ Payload c.a c.frame (view p u) f ix ∧
        Ready c.a (view p s) (view p u) ∧ Untouched c.a (appended c.a f (view p s)) (view p u)
      else At c p s u (c.base+928) ∧ u.regs.get? .x10 = some (1#64) ∧ Untouched c.a (view p s) (view p u) := by
  have ok := validEvent e.geometry b lim
  have small : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  obtain ⟨v,rv,hv,mv,v0,v1,v2⟩ := notifyArgs e h flag
  obtain ⟨a,ra,ha,site,ua,ba⟩ := toNotify e hv v0 v1 v2
  have sa : Untouched c.a (view p s) (view p a) := by
    apply Untouched.trans _ ua
    rw [mv]
    exact safe.trans ((workspace e).write _ 56 (by decide) (by decide) (by decide) _)
  have pa : Payload c.a c.frame (view p a) f ix := by
    refine Payload.keep ?_ small (stay e ba 48 424 (by decide))
    rw [mv]
    exact p0.withFlag small
  have arg : (view p a).read64 (c.frame+56) = f.subscribe := by
    refine (shield e ba 56 ⟨56,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p v).read64 (c.frame+56) = _
    rw [mv,RandomBlock.store_load]
  obtain ⟨data,bytes⟩ := notifyFields e.geometry (initialData e) sa pa arg
  obtain ⟨y,ry,hy,ret,my⟩ := notifyCall e env ha site ok data bytes
  rw [PeerTopic.statusEq] at ret
  by_cases fit : PeerTopic.fits (notification c.a.q f)
  · rw [if_pos fit] at ret
    obtain ⟨u,ru,hu,mu⟩ := overflowNo e hy ret rfl
    refine ⟨a,y,u,rv.append ra,ry,ru,?_⟩
    rw [if_pos fit,mu,my]
    have keep := eventOutside ok c.a.actions (view p a)
    refine ⟨hu,pa.keep small (stay e ?_ 48 424 (by decide)),?_,sa.appending f⟩
    · exact fun x hx => keep x (fun k => hx (.inr (.inr k)))
    · exact fun x hx away => (keep x away).trans (sa x hx)
  rw [if_neg fit] at ret
  obtain ⟨u,ru,hu,mu,st⟩ := overflowYes e hy ret (by decide)
  refine ⟨a,y,u,rv.append ra,ry,ru,?_⟩
  rw [if_neg fit,mu,my,PeerTopic.reference,if_neg fit]
  exact ⟨hu,st.trans ret,sa⟩

end Libp2p.RpcSub.RISCV64
