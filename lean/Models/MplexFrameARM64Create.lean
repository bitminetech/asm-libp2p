import Models.MplexFrameHistory
import Models.MplexFrameARM64Sites

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def createState (c : Call) (q : StreamNew.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ CreateSite c t ∧
    t.mem.read64 (c.frame+64) = StreamNew.conn q ∧
    t.mem.read64 (c.frame+72) = q.wire ∧
    t.mem.read64 (c.frame+80) = q.flags ∧
    project c.a (StreamNew.ARM64.result t q) = after

def Call.createArea (c : Call) (x : Word) :=
  c.nested x ∨ covers c.a.state c.a.extent x ∨ covers (c.frame+88) 8 x

def CreateEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → CreateSite c t →
    preparedState c.a s.mem (project c.a t.mem) →
    t.mem.read64 (c.frame+64) = StreamNew.conn c.a.q.stream →
    t.mem.read64 (c.frame+72) = c.a.q.stream.wire →
    t.mem.read64 (c.frame+80) = c.a.q.stream.flags →
    StreamNew.ARM64.CallBoundary c.create t c.a.q.stream ∧ (∀ x, StreamNew.ARM64.owned t c.a.q.stream x → c.createArea x)

structure CreateRun (c : Call) (t u : State) : Prop where
  entry : StreamNew.ARM64.CallBoundary c.create t c.a.q.stream
  site : CreateSite c t
  ran : StreamNew.ARM64.Run c.create t u c.a.q.stream
  bound : StreamNew.ARM64.cost c.create t c.a.q.stream ≤ 1350 + 11*c.a.q.stream.table.heads.length

end Libp2p.MplexFrame.ARM64
