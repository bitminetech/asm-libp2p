import Requirements.DerEncodeARM64Baseline

namespace Libp2p.DerEncode.ARM64

def requirements : Discv5.Baseline.Requirements := {
  image := imageARM64
  reference := ∀ os, (Libp2p.DerEncode.requirements (registered os)).reference
  abi := ∀ os, (Libp2p.DerEncode.requirements (registered os)).abi
  memorySafety := ∀ os, (Libp2p.DerEncode.requirements (registered os)).memorySafety
  termination := ∀ os, (Libp2p.DerEncode.requirements (registered os)).termination
  concurrency := ∀ os, (Libp2p.DerEncode.requirements (registered os)).concurrency
  publicTrace := ∀ os, (Libp2p.DerEncode.requirements (registered os)).publicTrace
  disclosure := ∀ os, (Libp2p.DerEncode.requirements (registered os)).disclosure
  timing := ∀ os, (Libp2p.DerEncode.requirements (registered os)).timing
  effects := ∀ os, (Libp2p.DerEncode.requirements (registered os)).effects
}

end Libp2p.DerEncode.ARM64
