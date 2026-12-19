import Models.ConnCloseHistory
import Models.ConnCloseARM64Sites
import Models.ConnCloseARM64Handle

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def sendState (c : Call) (q : ConnSendClose.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ SendSite c t ∧
    ConnSendClose.Inputs t.mem.read64 c.a.connection c.a.actions (c.frame+48) q ∧
    project c.a (ConnSendClose.ARM64.result t q) = after

structure SendEnvironment (c : Call) (s : State) : Prop where
  fields : ∀ m, marked c s (project c.a m) →
    m.read64 (c.a.connection+8) = c.a.q.send.flags ∧
    m.read64 c.a.actions = word c.a.q.send.extent ∧
    m.read64 (c.a.actions+8) = word c.a.q.send.offset ∧
    m.read64 (c.a.actions+16) = word c.a.q.send.count
  entry : ∀ t : State, Same c s t.mem → t.status = .Running → SendSite c t → marked c s (project c.a t.mem) →
    ConnSendClose.Valid c.a.q.send →
    ConnSendClose.Inputs t.mem.read64 c.a.connection c.a.actions (c.frame+48) c.a.q.send →
    ConnSendClose.ARM64.CallBoundary c.send t c.a.q.send ∧ ∀ x, ConnSendClose.ARM64.owned t c.a.q.send x → c.nested x ∨ c.a.writes x

structure SendRun (c : Call) (t u : State) : Prop where
  entry : ConnSendClose.ARM64.CallBoundary c.send t c.a.q.send
  site : SendSite c t
  ran : ConnSendClose.ARM64.Run c.send t u c.a.q.send
  bound : (ConnSendClose.ARM64.events c.send t c.a.q.send).length ≤ 24


end Libp2p.ConnClose.ARM64
