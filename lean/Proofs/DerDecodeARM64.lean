import Proofs.DerDecodeARM64Footprint

namespace Libp2p.DerDecode.ARM64

theorem sealedIntegerRegistration (os : OS) : RegisteredInteger os := by
  cases os <;> exact ⟨by decide, by decide⟩

theorem baseline (os : OS) : Discv5.Baseline.Equal (requirements (registered os)) :=
  completed (sealedIntegerRegistration os)

end Libp2p.DerDecode.ARM64
