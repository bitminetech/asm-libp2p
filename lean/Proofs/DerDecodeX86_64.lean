import Proofs.DerDecodeX86_64Footprint

namespace Libp2p.DerDecode.X86_64

theorem sealedIntegerRegistration (os : OS) : RegisteredInteger os := by
  cases os <;> exact ⟨by decide, by decide⟩

theorem baseline (os : OS) : Discv5.Baseline.Equal (requirements (registered os)) :=
  completed (sealedIntegerRegistration os)

end Libp2p.DerDecode.X86_64
