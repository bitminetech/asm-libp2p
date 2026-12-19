import Models.QClosedHistory
import Models.QClosedX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.QClosed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def SearchEnvironment (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → SearchSite c t →
    initial c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    QConnOf.X86_64.Entry c.search t c.a.q.lookup

structure SearchRun (c : Call) (t u : Cpu) : Prop where
  entry : QConnOf.X86_64.Entry c.search t c.a.q.lookup
  site : SearchSite c t
  ran : QConnOf.X86_64.Run c.search t c.a.q.lookup u


end Libp2p.QClosed.X86_64
