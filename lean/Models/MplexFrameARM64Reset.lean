import Models.MplexFrameHistory
import Models.MplexFrameARM64Sites

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def resetState (c : Call) (count value : Word) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ ResetSite c t ∧
    t.mem.read64 (c.frame+64) = value ∧
    t.mem.read64 (c.a.connection+1632) = count ∧
    project c.a (MuxRst.ARM64.referenceMemory t count (value.setWidth 32)) = after

def ResetEnvironment (c : Call) (s : State) (before : States c.a) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → ResetSite c t →
    before (project c.a t.mem) →
    t.mem.read64 (c.frame+64) = c.a.q.header+5 →
    MuxRst.ARM64.Entry c.reset t c.a.q.resets ((c.a.q.header+5 : Word).setWidth 32) ∧
    t.mem.read64 (c.a.connection+1632) = c.a.q.resets

structure ResetRun (c : Call) (t u : State) : Prop where
  entry : MuxRst.ARM64.Entry c.reset t c.a.q.resets ((c.a.q.header+5 : Word).setWidth 32)
  site : ResetSite c t
  input : t.mem.read64 (c.frame+64) = c.a.q.header+5
  ran : MuxRst.ARM64.Run c.reset t c.a.q.resets u

end Libp2p.MplexFrame.ARM64
