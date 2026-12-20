import Proofs.MplexFrameGeometry
import Proofs.MplexFrameX86_64View

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def kept (s : Cpu) := (ScoreMeshLeave.X86_64.saved s,s.mxcsr &&& 0xffc0#32)

structure Slots (c : Call) (_s : Cpu) (m : Arm64.Memory) : Prop where
  state : m.read64 (c.frame+16) = c.a.state
  actions : m.read64 (c.frame+24) = c.a.actions
  time : m.read64 (c.frame+32) = c.a.now
  input : m.read64 (c.frame+56) = c.a.input

structure Held (c : Call) (s t : Cpu) : Prop where
  live : t.ms = none
  frame : Same c s t.mem
  keep : kept t = kept s
  saved : Slots c s (view t.mem)

structure At (c : Call) (s t : Cpu) (ip : Word) : Prop extends Held c s t where
  ipAt : t.rip = ip
  stack : t.regs.rsp = c.frame


end Libp2p.MplexFrame.X86_64
