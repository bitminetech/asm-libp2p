import Models.ConnTeardownHistory
import Models.ConnTeardownARM64Sites

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def freeState (c : Call) (q : HeapFree.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ ReleaseSite c t ∧
    HeapFree.Inputs t.mem.read64 c.a.state (c.frame+64) q ∧
    project c.a (HeapFree.ARM64.result t q) = after

structure FreeEnvironment (c : Call) (s : State) (before : States c.a) : Prop where
  fields : ∀ m, before (project c.a m) → m.read64 (c.a.connection+128) = c.a.q.rx.offset ∧
    HeapFree.Holds m.read64 c.a.state (HeapFree.inputFields c.a.q.rx)
  entry : ∀ t : State, Same c s t.mem → t.status = .Running → ReleaseSite c t → before (project c.a t.mem) →
    HeapFree.Valid c.a.q.rx → HeapFree.Inputs t.mem.read64 c.a.state (c.frame+64) c.a.q.rx →
    HeapFree.ARM64.CallBoundary c.release t c.a.q.rx ∧
    ∀ x, HeapFree.ARM64.owned t c.a.q.rx x → c.nested x ∨ c.a.writes x

structure FreeRun (c : Call) (t u : State) : Prop where
  entry : HeapFree.ARM64.CallBoundary c.release t c.a.q.rx
  site : ReleaseSite c t
  ran : HeapFree.ARM64.Run c.release t u c.a.q.rx
  bound : (HeapFree.ARM64.events c.release t c.a.q.rx).length ≤ 922

def preFree (c : Call) := releaseAddressEvents c ++ releaseArgsEvents c ++ releaseCallEvents c
def postFree (c : Call) := restoreAddressEvents c ++ clearParserEvents c

def ClearRun (c : Call) (t u : State) (tr : State × State) :=
  Segment c.base t (preFree c) tr.1 ∧ FreeRun c tr.1 tr.2 ∧
    Segment c.base tr.2 (postFree c) u

end Libp2p.ConnTeardown.ARM64
