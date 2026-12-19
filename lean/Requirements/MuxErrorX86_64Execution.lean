import Models.MuxErrorX86_64Nested
import Models.MuxErrorX86_64Events
import Requirements.MuxErrorX86_64Closing
import Models.MuxErrorHistory
import Models.MuxErrorX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


abbrev Environment (rights : Rights) (c : Call) (s : Cpu) := CloseEnvironment rights c s

def result (c : Call) (s : Cpu) :=
  reference (fun q before => (0, closeState c q before)) c.a.q (initial c.a (byteView s.mem))

abbrev Report := ConnClose.X86_64.Report

def beginEvents (c : Call) := leadEvents c ++ prepareEvents c ++ closeCallEvents c

def Execution (rights : Rights) (c : Call) (s : Cpu) (tr : Report) (u : Cpu) :=
  ∃ a b, Segment rights c.base s (beginEvents c) a ∧ CloseRun rights c a tr b ∧ Segment rights c.base b (restoreEvents c) u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧
  (result c s).2 (project c.a (byteView u.mem))

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.MuxError.X86_64
