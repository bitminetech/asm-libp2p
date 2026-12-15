import Requirements.OnStreamReset
import Proofs.OnStreamCloseReference
import Proofs.StreamResetFields

namespace Libp2p.OnStreamReset

variable {q : Request}

theorem outcome (v : Valid q) : Outcome q := by
  have w : selected q = (if found q then OnStreamClose.slot q.row else 0) :=
    (OnStreamClose.outcome v.table).1
  refine ⟨?_,fun h => StreamReset.outcome (v.queue h)⟩
  rw [w]
  split
  · exact (v.slot (by assumption)).symm
  rfl

theorem selected_iff (v : Valid q) : selected q ≠ 0 ↔ found q := by
  rw [(outcome v).1]
  by_cases h : found q
  · have bound := (v.queue h).lower
    simp [h]; omega
  simp [h]

end Libp2p.OnStreamReset
