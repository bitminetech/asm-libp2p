import Requirements.DerDecodeReference
import Requirements.DerDecodeX86_64Baseline

namespace Libp2p.DerDecode.X86_64

def requirements : Discv5.Baseline.Requirements := {
  image := imageX86_64
  reference := AcceptedAgrees ∧ EthlibAccepted ∧
    ∀ os, (Libp2p.DerDecode.requirements (registered os)).reference
  abi := ∀ os, (Libp2p.DerDecode.requirements (registered os)).abi
  memorySafety := ∀ os, (Libp2p.DerDecode.requirements (registered os)).memorySafety
  termination := ∀ os, (Libp2p.DerDecode.requirements (registered os)).termination
  concurrency := ∀ os, (Libp2p.DerDecode.requirements (registered os)).concurrency
  publicTrace := ∀ os, (Libp2p.DerDecode.requirements (registered os)).publicTrace
  disclosure := ∀ os, (Libp2p.DerDecode.requirements (registered os)).disclosure
  timing := ∀ os, (Libp2p.DerDecode.requirements (registered os)).timing
  effects := ∀ os, (Libp2p.DerDecode.requirements (registered os)).effects
}

end Libp2p.DerDecode.X86_64
