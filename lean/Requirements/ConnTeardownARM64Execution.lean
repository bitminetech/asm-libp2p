import Models.ConnTeardownARM64Route
import Requirements.ConnTeardownARM64Closing

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


structure Report where
  streams : List Checkpoint
  route : RouteLog
  release : Checkpoint

def Execution (c : Call) (s : State) (tr : Report) (u : State) :=
  ∃ a b d f, Segment c.base s (leadEvents c) a ∧
    StreamsRun c c.a.q.streams a b tr.streams ∧
    RouteRun c b d tr.route ∧ ClearRun c d f tr.release ∧
    Segment c.base f (restoreEvents c) u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = 0 ∧
  (result c s).2 (project c.a u.mem)

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.ConnTeardown.ARM64
