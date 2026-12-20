import Models.YamuxFrameHistory
import Models.YamuxFrameARM64Sites

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def chooseState (c : Call) (q : YamuxStream.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ ChooseSite c t ∧
    t.mem.read64 (c.frame+64) = YamuxStream.conn q ∧
    t.mem.read64 (c.frame+72) = q.stream.wire ∧
    t.mem.read64 (c.frame+80) = q.side ∧
    project c.a (id (YamuxStream.reference Memory.write64 Memory.write32 c.a.state (c.frame+88) q t.mem)) = after

def Call.chooseArea (c : Call) (x : Word) :=
  c.nested x ∨ covers c.a.state c.a.extent x ∨ covers (c.frame+88) 8 x

def ChooseEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → ChooseSite c t →
    initial c.a s.mem (project c.a t.mem) →
    t.mem.read64 (c.frame+64) = YamuxStream.conn c.a.q.stream →
    t.mem.read64 (c.frame+72) = c.a.q.stream.stream.wire →
    t.mem.read64 (c.frame+80) = c.a.q.stream.side →
    YamuxStream.ARM64.CallBoundary c.choose t c.a.q.stream ∧ (∀ x, YamuxStream.ARM64.owned t c.a.q.stream x → c.chooseArea x) ∧
    (∀ x, YamuxStream.ARM64.scratch t x → c.nested x)

structure ChooseRun (c : Call) (t u : State) : Prop where
  entry : YamuxStream.ARM64.CallBoundary c.choose t c.a.q.stream
  site : ChooseSite c t
  ran : YamuxStream.ARM64.Run c.choose t u c.a.q.stream
  bound : ∃ records, YamuxStream.ARM64.Observed c.choose t c.a.q.stream t u (YamuxStream.ARM64.route c.a.q.stream) records ∧
    (records.map YamuxStream.ARM64.Record.cost).sum ≤ 1450 + 26*c.a.q.stream.chain.length + 11*c.a.q.stream.stream.table.heads.length

end Libp2p.YamuxFrame.ARM64
