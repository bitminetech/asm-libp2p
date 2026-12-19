import Proofs.ConnTeardownX86_64KillCall
import Proofs.ConnTeardownX86_64Marshal
import Proofs.ConnTeardownTrail

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}


theorem followKill (e : Boundary rights c s) (env : StreamEnvironment rights c s)
    {done tail : List StreamKill.Request} (atHead : c.a.q.streams = done ++ r :: tail)
    (hr : Member c.a.q r) (h : At c s t (c.base+42))
    (before : prior c s done (project c.a (view t.mem))) :
    ∃ a b u, Segment rights c.base t (prepareEvents c r ++ killCallEvents c) a ∧
      KillRun rights c r a b ∧ Segment rights c.base b (againEvents c) u ∧
      At c s u (c.base+42) ∧ prior c s (done ++ [r]) (project c.a (view u.mem)) := by
  have fields := env.fields done r tail atHead
  obtain ⟨v,rv,hv,tv,v0,v1,v2⟩ := marshal e hr (fun _ h => (fields _ (carry before h)).1) h
  obtain ⟨a,ra,ha,site,same,apart⟩ := toKill e hv v0 v1 v2
  have packet : Tracked c.a c.frame (view t.mem) (view a.mem) (envelope c.a r) := by
    refine ⟨tv.1.trans same,?_⟩
    intro j v eq
    obtain ⟨lo,hi,al,stored⟩ := tv.2 j v eq
    exact ⟨lo,hi,al,(shield e apart j ⟨j,by omega,hi,al,rfl⟩ (by omega)).trans stored⟩
  have priorA := carry before packet.1
  have input := fields _ priorA
  obtain ⟨b,rb,hb,post⟩ := executeKill e env atHead hr ha site priorA
    (streamInput hr input.1 input.2 packet)
  obtain ⟨u,ru,hu,mu⟩ := againYes e hb
  refine ⟨a,b,u,rv.append ra,rb,ru,hu,?_⟩
  rw [mu,prior,drainAppend]
  exact post

theorem streamLoop (e : Boundary rights c s) (env : StreamEnvironment rights c s)
    (todo done : List StreamKill.Request) (plan : c.a.q.streams = done ++ todo)
    (ok : ∃ used, Chain c.a.q todo used)
    (h : At c s t (c.base+42)) (before : prior c s done (project c.a (view t.mem))) :
    ∃ u tr, StreamsRun rights c todo t u tr ∧ At c s u (c.base+472) ∧
      drained c s (project c.a (view u.mem)) ∧
      u.regs.rdi = c.a.state ∧ u.regs.r8 = c.a.connection := by
  induction todo generalizing t done with
  | nil =>
    rw [List.append_nil] at plan
    subst done
    obtain ⟨u,run,hu,mu,u0,u4⟩ := leaveLoop e h (env.empty _ before)
    exact ⟨u,[],⟨run,rfl⟩,hu,by rw [mu];exact before,u0,u4⟩
  | cons r rs ih =>
    obtain ⟨used,valid⟩ := ok
    rw [Chain] at valid
    obtain ⟨member,_,_,_,rest⟩ := valid
    obtain ⟨a,b,d,ra,rb,rd,hd,pd⟩ := followKill e env plan member h before
    obtain ⟨u,tr,run,hu,post,u0,u4⟩ := ih (done++[r]) (by simpa using plan) ⟨_,rest⟩ hd pd
    exact ⟨u,(a,b)::tr,⟨a,b,d,tr,ra,rb,rd,run,rfl⟩,hu,post,u0,u4⟩

theorem drainStreams (e : Boundary rights c s) (env : StreamEnvironment rights c s) :
    ∃ a u tr, Segment rights c.base s (leadEvents c) a ∧ StreamsRun rights c c.a.q.streams a u tr ∧
      At c s u (c.base+472) ∧ drained c s (project c.a (view u.mem)) ∧
      u.regs.rdi = c.a.state ∧ u.regs.r8 = c.a.connection := by
  obtain ⟨a,run,h,clean⟩ := enter e
  have pre : prior c s [] (project c.a (view s.mem)) := rfl
  obtain ⟨u,tr,more,hu,post,u0,u4⟩ := streamLoop e env c.a.q.streams [] rfl e.geometry.chain h (carry pre clean)
  exact ⟨a,u,tr,run,more,hu,post,u0,u4⟩

end Libp2p.ConnTeardown.X86_64
