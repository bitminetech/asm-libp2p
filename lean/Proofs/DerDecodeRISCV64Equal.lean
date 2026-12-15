import Proofs.DerDecodeReference
import Proofs.DerDecodeRISCV64
import Requirements.DerDecodeRISCV64Equal

namespace Libp2p.DerDecode.RISCV64

theorem equal : Discv5.Baseline.Equal requirements := by
  exact ⟨⟨@accepted_agrees, @ethlib_accepted, baseline.reference⟩, baseline.abi,
    baseline.memorySafety, baseline.termination, baseline.concurrency, baseline.publicTrace,
    baseline.disclosure, baseline.timing, baseline.effects⟩

end Libp2p.DerDecode.RISCV64
