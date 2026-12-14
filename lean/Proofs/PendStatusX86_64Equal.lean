import Requirements.PendStatusX86_64Equal
import Proofs.PendStatusReference
import Proofs.ShellConnEventX86_64Equal

namespace Libp2p.PendStatus.X86_64

theorem equal : Discv5.Baseline.Equal requirements := by
  have h := Libp2p.ShellConnEvent.X86_64.equal
  exact ⟨⟨h.reference, refinement⟩, h.abi, h.memorySafety, h.termination, h.concurrency,
    h.publicTrace, h.disclosure, h.timing, h.effects⟩

end Libp2p.PendStatus.X86_64
