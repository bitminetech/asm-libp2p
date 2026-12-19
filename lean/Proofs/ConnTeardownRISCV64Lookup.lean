import Proofs.ConnTeardownRISCV64SearchCall
import Proofs.ConnTeardownRISCV64Peers
import Proofs.ConnTeardownRISCV64Seek
import Proofs.ConnTeardownRISCV64Choice
import Proofs.ConnTeardownRISCV64Branch2
import Models.ConnTeardownRISCV64Lookup
import Proofs.ConnTeardownPrimary
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem lookupPeer (e : Boundary c p s) (env : PeerEnvironment c p s before)
    (bound : c.a.q.peer ≠ -1) (h : At c p s t (c.base+372)) (prev : before (project c.a (view p t)))
    (in0 : t.regs.get? .x10 = some (c.a.state)) (in3 : t.regs.get? .x13 = some (c.a.q.peer)) (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u m, Segment c.base c.caller t (lookupEvents c) u ∧ At c p s u (c.base+436) ∧
      detached c before (project c.a m) ∧ Tracked c.a c.frame m (view p u) (preparedQuery c.a) ∧
      u.regs.get? .x10 = some (c.a.state) ∧ u.regs.get? .x15 = some ((c.a.q.primary * 1680#64 + word c.a.q.connections)) ∧
      u.regs.get? .x16 = some (word (conn c.a.q)) := by
  obtain ⟨v,rv,hv,mv,v0,v3⟩ := detach e h in0 in3 in4
  have base : detached c before (project c.a (view p v)) := ⟨_,prev,congrArg (project c.a) mv.symm⟩
  obtain ⟨a,ra,ha,ma,a0,a3,a6⟩ := query e hv v0 v3
  have ta := Tracked.move (remember e (remember e (Tracked.start c.a c.frame (view p v)) 64 (c.a.q.peer) (by decide) (by decide) (by decide)) 72 (word (conn c.a.q)) (by decide) (by decide) (by decide)) ma
  obtain ⟨b,rb,hb,mb,b0,b3,b6⟩ := recordOffset e ha a0 a3 a6
    (env.primaryData bound _ (carry base ta.1)).1
  obtain ⟨d,rd,hd,md,d0,d3,d6⟩ := peerPointer e hb b0 (b3.trans (congrArg some (rowOffset c.a.q))) b6
  have td := Tracked.move ta (md.trans mb)
  obtain ⟨f,rf,hf,mf,f0,f5,f6⟩ := rememberPeer e bound hd d0 (d3.trans (congrArg some (BitVec.add_comm _ _))) d6
    (env.primaryData bound _ (carry base td.1)).2.1
  have tf := Tracked.move (remember e td 56 (c.a.peer) (by decide) (by decide) (by decide)) mf
  obtain ⟨u,ru,hu,mu,u0,u5,u6⟩ := primaryOffset e hf f0 f5 f6 (env.primaryData bound _ (carry base tf.1)).2.2
  exact ⟨u,_,((((rv.append ra).append rb).append rd).append rf).append ru,hu,base,Tracked.move tf mu,u0,u5,u6⟩

theorem startLookup (e : Boundary c p s) (env : PeerEnvironment c p s before)
    (main : primary c.a.q) (h : At c p s t (c.base+436)) (prev : detached c before (project c.a m))
    (tr : Tracked c.a c.frame m (view p t) (preparedQuery c.a))
    (in0 : t.regs.get? .x10 = some (c.a.state)) (in5 : t.regs.get? .x15 = some ((c.a.q.primary * 1680#64 + word c.a.q.connections)))
    (in6 : t.regs.get? .x16 = some (word (conn c.a.q))) :
    ∃ a u, Segment c.base c.caller t (initiateEvents c) a ∧ SearchRun c p a u ∧
      At c p s u (c.base+452) ∧ Tracked c.a c.frame m (view p u) (heldQuery c.a) := by
  obtain ⟨v,rv,hv,mv,v0⟩ := secondaryNo e h in5 in6 ((primaryTest e.geometry main.1).mpr main.2)
  obtain ⟨d,rd,hd,md,d0,d1,d2⟩ := seekArgs e hv (v0.trans in0)
  obtain ⟨a,ra,ha,site,same,apart⟩ := toSearch e hd d0 d1 d2
  have td := Tracked.move tr (md.trans mv)
  have ta : Tracked c.a c.frame m (view p a) (preparedQuery c.a) := by
    refine ⟨td.1.trans same,?_⟩
    intro j v eq
    obtain ⟨lo,hi,al,stored⟩ := td.2 j v eq
    exact ⟨lo,hi,al,(shield e apart j ⟨j,by omega,hi,al,rfl⟩ (by omega)).trans stored⟩
  obtain ⟨u,ru,hu,mu⟩ := findOther e env main ha site (carry prev ta.1) (ta.read 64 _ rfl) (ta.read 72 _ rfl)
  exact ⟨a,u,(rv.append rd).append ra,ru,hu,Tracked.move (remember e ta 80 (word (alternate c.a.q)) (by decide) (by decide) (by decide)) mu⟩

end Libp2p.ConnTeardown.RISCV64
