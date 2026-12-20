import Models.RpcPartialARM64Sites

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def DigestEnvironment (c : Call) (s : State) :=
  ∀ (bs : List UInt8), bs.length ≤ 256 → ∀ t : State, Same c s t.mem → t.status = .Running →
    DigestSite c t → t.mem.read64 (c.frame+192) = word bs.length →
    (∀ j < bs.length, t.mem.read8 (c.frame+208+word j) = (bs[j]?.getD 0).toBitVec) →
    Hash.ARM64.Entry c.digest t bs

structure DigestRun (c : Call) (bs : List UInt8) (t u : State) : Prop where
  entry : Hash.ARM64.Entry c.digest t bs
  site : DigestSite c t
  ran : Hash.ARM64.Run c.digest t bs u

end Libp2p.RpcPartial.ARM64
