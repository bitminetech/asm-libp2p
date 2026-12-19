import Models.ConnTeardownX86_64Route
import Requirements.ConnTeardownX86_64Closing

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


structure Report where
  streams : List Checkpoint
  route : RouteLog
  release : Checkpoint

def Execution (rights : Rights) (c : Call) (s : Cpu) (tr : Report) (u : Cpu) :=
  ∃ a b d f, Segment rights c.base s (leadEvents c) a ∧
    StreamsRun rights c c.a.q.streams a b tr.streams ∧
    RouteRun rights c b d tr.route ∧ ClearRun rights c d f tr.release ∧
    Segment rights c.base f (restoreEvents c) u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧
  (result c s).2 (project c.a (byteView u.mem))

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.ConnTeardown.X86_64
