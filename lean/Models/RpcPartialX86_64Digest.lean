import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcPartialX86_64Sites

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

open Crypto.X86_64 (byteView)

def DigestEnvironment (c : Call) (s : Cpu) :=
  ∀ (bs : List UInt8), bs.length ≤ 256 → ∀ t : Cpu, Same c s t.mem → t.ms = none →
    DigestSite c t → (byteView t.mem).read64 (c.frame+192) = word bs.length →
    (∀ j < bs.length, (byteView t.mem).read8 (c.frame+208+word j) = (bs[j]?.getD 0).toBitVec) →
    Hash.X86_64.Entry c.digest t bs

structure DigestRun (c : Call) (bs : List UInt8) (t u : Cpu) : Prop where
  entry : Hash.X86_64.Entry c.digest t bs
  site : DigestSite c t
  ran : Hash.X86_64.Run c.digest t bs u

end Libp2p.RpcPartial.X86_64
