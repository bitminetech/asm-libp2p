import Models.MuxErrorARM64Nested
import Models.MuxErrorARM64Events
import Requirements.MuxErrorARM64Closing
import Models.MuxErrorHistory
import Models.MuxErrorARM64Sites

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


abbrev Environment (c : Call) (s : State) := CloseEnvironment c s

def result (c : Call) (s : State) :=
  reference (fun q before => (0, closeState c q before)) c.a.q (initial c.a s.mem)

abbrev Report := ConnClose.ARM64.Report

def beginEvents (c : Call) := leadEvents c ++ prepareEvents c ++ closeCallEvents c

def Execution (c : Call) (s : State) (tr : Report) (u : State) :=
  ∃ a b, Segment c.base s (beginEvents c) a ∧ CloseRun c a tr b ∧ Segment c.base b (restoreEvents c) u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = 0 ∧
  (result c s).2 (project c.a u.mem)

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.MuxError.ARM64
