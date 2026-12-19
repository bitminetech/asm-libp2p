import Proofs.MuxErrorARM64Enter

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem Slots.retain (h : Slots c s m)
    (unchanged : ∀ j : Nat, 0 ≤ j → j < 32 → j % 8 = 0 →
      n.read64 (c.frame+word j) = m.read64 (c.frame+word j)) : Slots c s n := by
  constructor
  · simpa [word] using (unchanged 0 (by decide) (by decide) (by decide)).trans  (by simpa [word] using h.fp)
  · exact (unchanged 8 (by decide) (by decide) (by decide)).trans h.link
  · exact (unchanged 16 (by decide) (by decide) (by decide)).trans h.reason
  · exact (unchanged 24 (by decide) (by decide) (by decide)).trans h.selected


end Libp2p.MuxError.ARM64
