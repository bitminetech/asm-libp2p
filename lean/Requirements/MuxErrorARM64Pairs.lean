import Requirements.MuxErrorARM64Execution

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def SameTrace (c : Call) (x y : Report) :=
  ConnClose.ARM64.SameTrace (c.inner (request c.a.q)) x y

def PublicTraceClaim : Prop := ∀ c s t, Entry c s → Entry c t →
  ∃ xs ys u v, Execution c s xs u ∧ Execution c t ys v ∧ SameTrace c xs ys

end Libp2p.MuxError.ARM64
