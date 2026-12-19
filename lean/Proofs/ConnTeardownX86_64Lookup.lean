import Proofs.ConnTeardownX86_64SearchCall
import Proofs.ConnTeardownX86_64Peers
import Proofs.ConnTeardownX86_64Seek
import Proofs.ConnTeardownX86_64Choice
import Proofs.ConnTeardownX86_64Branch2
import Models.ConnTeardownX86_64Lookup
import Proofs.ConnTeardownPrimary

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem lookupPeer (e : Boundary rights c s) (env : PeerEnvironment rights c s before)
    (bound : c.a.q.peer ≠ -1) (h : At c s t (c.base+486)) (prev : before (project c.a (view t.mem)))
    (in0 : t.regs.rdi = c.a.state) (in3 : t.regs.rcx = c.a.q.peer) (in4 : t.regs.r8 = c.a.connection) :
    ∃ u m, Segment rights c.base t (lookupEvents c) u ∧ At c s u (c.base+566) ∧
      detached c before (project c.a m) ∧ Tracked c.a c.frame m (view u.mem) (preparedQuery c.a) ∧
      u.regs.rdi = c.a.state ∧ u.regs.r9 = (c.a.q.primary * 1680#64 + word c.a.q.connections) ∧
      u.regs.r10 = word (conn c.a.q) := by
  obtain ⟨v,rv,hv,mv,v0,v3⟩ := detach e h in0 in3 in4
  have base : detached c before (project c.a (view v.mem)) := ⟨_,prev,congrArg (project c.a) mv.symm⟩
  obtain ⟨a,ra,ha,ma,a0,a3,a6⟩ := query e hv v0 v3
  have ta := Tracked.move (remember e (remember e (Tracked.start c.a c.frame (view v.mem)) 64 (c.a.q.peer) (by decide) (by decide) (by decide)) 72 (word (conn c.a.q)) (by decide) (by decide) (by decide)) ma
  obtain ⟨b,rb,hb,mb,b0,b3,b6⟩ := recordOffset e ha a0 a3 a6
    (env.primaryData bound _ (carry base ta.1)).1
  obtain ⟨d,rd,hd,md,d0,d3,d6⟩ := peerPointer e hb b0 (b3.trans (rowOffset c.a.q)) b6
  have td := Tracked.move ta (md.trans mb)
  obtain ⟨f,rf,hf,mf,f0,f5,f6⟩ := rememberPeer e bound hd d0 (d3.trans (BitVec.add_comm _ _)) d6
    (env.primaryData bound _ (carry base td.1)).2.1
  have tf := Tracked.move (remember e td 56 (c.a.peer) (by decide) (by decide) (by decide)) mf
  obtain ⟨u,ru,hu,mu,u0,u5,u6⟩ := primaryOffset e hf f0 f5 f6 (env.primaryData bound _ (carry base tf.1)).2.2
  exact ⟨u,_,((((rv.append ra).append rb).append rd).append rf).append ru,hu,base,Tracked.move tf mu,u0,u5,u6⟩

theorem startLookup (e : Boundary rights c s) (env : PeerEnvironment rights c s before)
    (main : primary c.a.q) (h : At c s t (c.base+566)) (prev : detached c before (project c.a m))
    (tr : Tracked c.a c.frame m (view t.mem) (preparedQuery c.a))
    (in0 : t.regs.rdi = c.a.state) (in5 : t.regs.r9 = (c.a.q.primary * 1680#64 + word c.a.q.connections))
    (in6 : t.regs.r10 = word (conn c.a.q)) :
    ∃ a u, Segment rights c.base t (initiateEvents c) a ∧ SearchRun rights c a u ∧
      At c s u (c.base+590) ∧ Tracked c.a c.frame m (view u.mem) (heldQuery c.a) := by
  obtain ⟨v,rv,hv,mv,v0⟩ := secondaryNo e h in5 in6 ((primaryTest e.geometry main.1).mpr main.2)
  obtain ⟨d,rd,hd,md,d0,d1,d2⟩ := seekArgs e hv (v0.trans in0)
  obtain ⟨a,ra,ha,site,same,apart⟩ := toSearch e hd d0 d1 d2
  have td := Tracked.move tr (md.trans mv)
  have ta : Tracked c.a c.frame m (view a.mem) (preparedQuery c.a) := by
    refine ⟨td.1.trans same,?_⟩
    intro j v eq
    obtain ⟨lo,hi,al,stored⟩ := td.2 j v eq
    exact ⟨lo,hi,al,(shield e apart j ⟨j,by omega,hi,al,rfl⟩ (by omega)).trans stored⟩
  obtain ⟨u,ru,hu,mu⟩ := findOther e env main ha site (carry prev ta.1) (ta.read 64 _ rfl) (ta.read 72 _ rfl)
  exact ⟨a,u,(rv.append rd).append ra,ru,hu,Tracked.move (remember e ta 80 (word (alternate c.a.q)) (by decide) (by decide) (by decide)) mu⟩

end Libp2p.ConnTeardown.X86_64
