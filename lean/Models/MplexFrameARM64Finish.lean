import Models.MplexFramePacket
import Models.MplexFrameARM64Sites

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def finishState (c : Call) (q : MuxEndFrame.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ FinishFrameSite c t ∧
    EndPacket q c.frame t.mem ∧ project c.a (MuxEndFrame.ARM64.result c.finishFrame t q) = after

def FinishEnvironment (c : Call) (s : State) (before : States c.a) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → FinishFrameSite c t →
    before (project c.a t.mem) →
    EndPacket c.a.q.finish c.frame t.mem →
    MuxEndFrame.ARM64.CallBoundary c.finishFrame t c.a.q.finish ∧ (∀ x, MuxEndFrame.ARM64.owned t c.a.q.finish x → c.nested x ∨ c.a.writes x)

structure FinishRun (c : Call) (t u : State) : Prop where
  entry : MuxEndFrame.ARM64.CallBoundary c.finishFrame t c.a.q.finish
  site : FinishFrameSite c t
  input : EndPacket c.a.q.finish c.frame t.mem
  ran : MuxEndFrame.ARM64.Run c.finishFrame t u c.a.q.finish
  bound : ∃ records, MuxEndFrame.ARM64.Traced c.finishFrame t u c.a.q.finish records ∧
    (MuxEndFrame.ARM64.entry c.finishFrame t c.a.q.finish).length + records.cost +
      (MuxEndFrame.ARM64.resume c.finishFrame c.a.q.finish).length + (MuxEndFrame.ARM64.exitPath c.finishFrame t).length ≤ 2100 + 942*c.a.q.finish.kill.reset.nodes.length

end Libp2p.MplexFrame.ARM64
