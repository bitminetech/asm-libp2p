import Requirements.PendStatusARM64Equal
import Proofs.PendStatusReference
import Proofs.ShellConnEventARM64Equal

namespace Libp2p.PendStatus.ARM64

theorem equal : Discv5.Baseline.Equal requirements := by
  have h := Libp2p.ShellConnEvent.ARM64.equal
  exact ⟨⟨h.reference, refinement⟩, h.abi, h.memorySafety, h.termination, h.concurrency,
    h.publicTrace, h.disclosure, h.timing, h.effects⟩

end Libp2p.PendStatus.ARM64
