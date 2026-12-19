import Proofs.ConnTeardownARM64KillCall
import Proofs.ConnTeardownARM64Marshal
import Proofs.ConnTeardownTrail

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}


theorem followKill (e : Boundary c s) (env : StreamEnvironment c s)
    {done tail : List StreamKill.Request} (atHead : c.a.q.streams = done ++ r :: tail)
    (hr : Member c.a.q r) (h : At c s t (c.base+40))
    (before : prior c s done (project c.a t.mem)) :
    ∃ a b u, Segment c.base t (prepareEvents c r ++ killCallEvents c) a ∧
      KillRun c r a b ∧ Segment c.base b (againEvents c) u ∧
      At c s u (c.base+40) ∧ prior c s (done ++ [r]) (project c.a u.mem) := by
  have fields := env.fields done r tail atHead
  obtain ⟨v,rv,hv,tv,v0,v1,v2⟩ := marshal e hr (fun _ h => (fields _ (carry before h)).1) h
  obtain ⟨a,ra,ha,site,same,apart⟩ := toKill e hv v0 v1 v2
  have packet : Tracked c.a c.frame t.mem a.mem (envelope c.a r) := by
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

theorem streamLoop (e : Boundary c s) (env : StreamEnvironment c s)
    (todo done : List StreamKill.Request) (plan : c.a.q.streams = done ++ todo)
    (ok : ∃ used, Chain c.a.q todo used)
    (h : At c s t (c.base+40)) (before : prior c s done (project c.a t.mem)) :
    ∃ u tr, StreamsRun c todo t u tr ∧ At c s u (c.base+360) ∧
      drained c s (project c.a u.mem) ∧
      u.readReg64 .x0 = c.a.state ∧ u.readReg64 .x4 = c.a.connection := by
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

theorem drainStreams (e : Boundary c s) (env : StreamEnvironment c s) :
    ∃ a u tr, Segment c.base s (leadEvents c) a ∧ StreamsRun c c.a.q.streams a u tr ∧
      At c s u (c.base+360) ∧ drained c s (project c.a u.mem) ∧
      u.readReg64 .x0 = c.a.state ∧ u.readReg64 .x4 = c.a.connection := by
  obtain ⟨a,run,h,clean⟩ := enter e
  have pre : prior c s [] (project c.a s.mem) := rfl
  obtain ⟨u,tr,more,hu,post,u0,u4⟩ := streamLoop e env c.a.q.streams [] rfl e.geometry.chain h (carry pre clean)
  exact ⟨a,u,tr,run,more,hu,post,u0,u4⟩

end Libp2p.ConnTeardown.ARM64
