import Requirements.DerIntX86_64Baseline

namespace Libp2p.DerInt.X86_64

def requirements : Discv5.Baseline.Requirements := {
  image := image
  reference := ∀ os, (Libp2p.DerInt.requirements (registered os)).reference
  abi := ∀ os, (Libp2p.DerInt.requirements (registered os)).abi
  memorySafety := ∀ os, (Libp2p.DerInt.requirements (registered os)).memorySafety
  termination := ∀ os, (Libp2p.DerInt.requirements (registered os)).termination
  concurrency := ∀ os, (Libp2p.DerInt.requirements (registered os)).concurrency
  publicTrace := ∀ os, (Libp2p.DerInt.requirements (registered os)).publicTrace
  disclosure := ∀ os, (Libp2p.DerInt.requirements (registered os)).disclosure
  timing := ∀ os, (Libp2p.DerInt.requirements (registered os)).timing
  effects := ∀ os, (Libp2p.DerInt.requirements (registered os)).effects
}

end Libp2p.DerInt.X86_64
