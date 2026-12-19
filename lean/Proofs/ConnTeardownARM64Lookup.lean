import Proofs.ConnTeardownARM64SearchCall
import Proofs.ConnTeardownARM64Peers
import Proofs.ConnTeardownARM64Seek
import Proofs.ConnTeardownARM64Choice
import Proofs.ConnTeardownARM64Branch2
import Models.ConnTeardownARM64Lookup
import Proofs.ConnTeardownPrimary

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem lookupPeer (e : Boundary c s) (env : PeerEnvironment c s before)
    (bound : c.a.q.peer ≠ -1) (h : At c s t (c.base+372)) (prev : before (project c.a t.mem))
    (in0 : t.readReg64 .x0 = c.a.state) (in3 : t.readReg64 .x3 = c.a.q.peer) (in4 : t.readReg64 .x4 = c.a.connection) :
    ∃ u m, Segment c.base t (lookupEvents c) u ∧ At c s u (c.base+436) ∧
      detached c before (project c.a m) ∧ Tracked c.a c.frame m u.mem (preparedQuery c.a) ∧
      u.readReg64 .x0 = c.a.state ∧ u.readReg64 .x5 = (c.a.q.primary * 1680#64 + word c.a.q.connections) ∧
      u.readReg64 .x6 = word (conn c.a.q) := by
  obtain ⟨v,rv,hv,mv,v0,v3⟩ := detach e h in0 in3 in4
  have base : detached c before (project c.a v.mem) := ⟨_,prev,congrArg (project c.a) mv.symm⟩
  obtain ⟨a,ra,ha,ma,a0,a3,a6⟩ := query e hv v0 v3
  have ta := Tracked.move (remember e (remember e (Tracked.start c.a c.frame v.mem) 64 (c.a.q.peer) (by decide) (by decide) (by decide)) 72 (word (conn c.a.q)) (by decide) (by decide) (by decide)) ma
  obtain ⟨b,rb,hb,mb,b0,b3,b6⟩ := recordOffset e ha a0 a3 a6
    (env.primaryData bound _ (carry base ta.1)).1
  obtain ⟨d,rd,hd,md,d0,d3,d6⟩ := peerPointer e hb b0 (b3.trans (rowOffset c.a.q)) b6
  have td := Tracked.move ta (md.trans mb)
  obtain ⟨f,rf,hf,mf,f0,f5,f6⟩ := rememberPeer e bound hd d0 (d3.trans (BitVec.add_comm _ _)) d6
    (env.primaryData bound _ (carry base td.1)).2.1
  have tf := Tracked.move (remember e td 56 (c.a.peer) (by decide) (by decide) (by decide)) mf
  obtain ⟨u,ru,hu,mu,u0,u5,u6⟩ := primaryOffset e hf f0 f5 f6 (env.primaryData bound _ (carry base tf.1)).2.2
  exact ⟨u,_,((((rv.append ra).append rb).append rd).append rf).append ru,hu,base,Tracked.move tf mu,u0,u5,u6⟩

theorem startLookup (e : Boundary c s) (env : PeerEnvironment c s before)
    (main : primary c.a.q) (h : At c s t (c.base+436)) (prev : detached c before (project c.a m))
    (tr : Tracked c.a c.frame m t.mem (preparedQuery c.a))
    (in0 : t.readReg64 .x0 = c.a.state) (in5 : t.readReg64 .x5 = (c.a.q.primary * 1680#64 + word c.a.q.connections))
    (in6 : t.readReg64 .x6 = word (conn c.a.q)) :
    ∃ a u, Segment c.base t (initiateEvents c) a ∧ SearchRun c a u ∧
      At c s u (c.base+456) ∧ Tracked c.a c.frame m u.mem (heldQuery c.a) := by
  obtain ⟨v,rv,hv,mv,v0⟩ := secondaryNo e h in5 in6 ((primaryTest e.geometry main.1).mpr main.2)
  obtain ⟨d,rd,hd,md,d0,d1,d2⟩ := seekArgs e hv (v0.trans in0)
  obtain ⟨a,ra,ha,site,same,apart⟩ := toSearch e hd d0 d1 d2
  have td := Tracked.move tr (md.trans mv)
  have ta : Tracked c.a c.frame m a.mem (preparedQuery c.a) := by
    refine ⟨td.1.trans same,?_⟩
    intro j v eq
    obtain ⟨lo,hi,al,stored⟩ := td.2 j v eq
    exact ⟨lo,hi,al,(shield e apart j ⟨j,by omega,hi,al,rfl⟩ (by omega)).trans stored⟩
  obtain ⟨u,ru,hu,mu⟩ := findOther e env main ha site (carry prev ta.1) (ta.read 64 _ rfl) (ta.read 72 _ rfl)
  exact ⟨a,u,(rv.append rd).append ra,ru,hu,Tracked.move (remember e ta 80 (word (alternate c.a.q)) (by decide) (by decide) (by decide)) mu⟩

end Libp2p.ConnTeardown.ARM64
