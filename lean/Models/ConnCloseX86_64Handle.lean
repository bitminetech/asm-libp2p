import Models.ConnCloseHistory
import Models.ConnCloseX86_64Sites
import Models.ConnCloseX86_64Nested
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def drained (c : Call) (s : Cpu) :=
  closeState c c.a.q.close (initial c.a (byteView s.mem))

def marked (c : Call) (s : Cpu) :=
  writeState c.a (drained c s) c.a.connection (closingWord c.a.q.header)

def HandleEnvironment (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → MakehandleSite c t →
    marked c s (project c.a (byteView t.mem)) →
    ConnHandle.X86_64.Entry c.makeHandle t c.a.extent c.a.q.pick ∧ ∀ x, MplexHeader.Span (ConnHandle.X86_64.privateStack t) 64 x → c.nested x

structure HandleRun (c : Call) (t u : Cpu) : Prop where
  entry : ConnHandle.X86_64.Entry c.makeHandle t c.a.extent c.a.q.pick
  site : MakehandleSite c t
  ran : ConnHandle.X86_64.Run c.makeHandle t c.a.q.pick u


end Libp2p.ConnClose.X86_64
