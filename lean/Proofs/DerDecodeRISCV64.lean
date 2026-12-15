import Proofs.DerDecodeRISCV64Footprint

namespace Libp2p.DerDecode.RISCV64

theorem sealedIntegerRegistration : RegisteredInteger := ⟨by decide, by decide⟩

theorem baseline : Discv5.Baseline.Equal (requirements registered) := completed sealedIntegerRegistration

end Libp2p.DerDecode.RISCV64
