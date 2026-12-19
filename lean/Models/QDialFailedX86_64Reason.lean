import Models.QDialFailedHistory
import Models.QDialFailedX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def ReasonEnvironment (c : Call) (s : Cpu) :=
  ∀ t : Cpu, Same c s t.mem → t.ms = none → ReasonSite c t →
    initial c.a (byteView s.mem) (project c.a (byteView t.mem)) →
    QReason.X86_64.Entry c.reason t

structure ReasonRun (c : Call) (t u : Cpu) : Prop where
  entry : QReason.X86_64.Entry c.reason t
  site : ReasonSite c t
  ran : QReason.X86_64.Run c.reason t u


end Libp2p.QDialFailed.X86_64
