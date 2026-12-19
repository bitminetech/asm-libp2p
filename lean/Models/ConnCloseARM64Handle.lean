import Models.ConnCloseHistory
import Models.ConnCloseARM64Sites
import Models.ConnCloseARM64Nested

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def drained (c : Call) (s : State) :=
  closeState c c.a.q.close (initial c.a s.mem)

def marked (c : Call) (s : State) :=
  writeState c.a (drained c s) c.a.connection (closingWord c.a.q.header)

def HandleEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → MakehandleSite c t →
    marked c s (project c.a t.mem) →
    ConnHandle.ARM64.Entry c.makeHandle t c.a.extent c.a.q.pick ∧ ∀ x, MplexHeader.Span (ConnHandle.ARM64.frame t) 48 x → c.nested x

structure HandleRun (c : Call) (t u : State) : Prop where
  entry : ConnHandle.ARM64.Entry c.makeHandle t c.a.extent c.a.q.pick
  site : MakehandleSite c t
  ran : ConnHandle.ARM64.Run c.makeHandle t c.a.q.pick u


end Libp2p.ConnClose.ARM64
