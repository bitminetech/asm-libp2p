import Requirements.CheckEventARM64ABI

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


def childEvents (c : Call) := CheckAddr.ARM64.path.map (CheckAddr.ARM64.eventAt c.addr (c.a.input+24))

structure CallRun (c : Call) (t u : State) : Prop where
  entry : CheckAddr.ARM64.Entry c.addr t
  trace : CheckAddr.ARM64.callTrace c.addr t = childEvents c
  run : CheckAddr.ARM64.Run c.addr t u
  steps : VarintLength.ARM64.StepsN (CheckAddr.ARM64.program c.addr) 10 t u

def Entry (c : Call) (s : State) := Boundary c s

def Ending (c : Call) (t u : State) : Verdict → Prop
  | .reject => Segment c.base t (invalidEvents c) u
  | .accept => Segment c.base t (acceptEvents c) u
  | .checkAddress => ∃ y, Segment c.base t (delegateEvents c) y ∧ CallRun c y u

def Execution (c : Call) (s : State) (xs : List Gate) (u : State) :=
  Walk c.a.q .g0 xs (finish (validate c.a.q)) ∧
  ∃ x t z, Segment c.base s (setupEvents c) x ∧
    Segment c.base x (xs.flatMap (events c)) t ∧ Ending c t z (validate c.a.q) ∧
    Segment c.base z (cleanupEvents c) u

def closingCost (c : Call) : Verdict → Nat
  | .reject => (invalidEvents c).length
  | .accept => (acceptEvents c).length
  | .checkAddress => (delegateEvents c).length + (childEvents c).length

def Bounded (c : Call) (xs : List Gate) :=
  (setupEvents c).length + (xs.flatMap (events c)).length +
    closingCost c (validate c.a.q) + (cleanupEvents c).length ≤ 9049

def Good (c : Call) (s u : State) :=
  u.readReg64 .x0 = (status c.a.q) ∧ ABI c s u ∧ Same c s u.mem

end Libp2p.CheckEvent.ARM64
