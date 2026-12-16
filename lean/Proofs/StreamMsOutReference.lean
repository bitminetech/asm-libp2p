import Requirements.StreamMsOut
import Proofs.StreamQueueReference
import Proofs.MsPutReference

namespace Libp2p.StreamMsOut

theorem correct {q : Request} (v : Valid q) : Correct q := by
  refine ⟨rfl,?_,StreamQueue.correct v.queue⟩
  change (MsPut.reference q.slice).length ≤ 136
  rw [(MsPut.bounds v.slice).1]
  have s := v.slice.size
  unfold MsPut.Request.total MsPut.Request.length MsPut.Request.width
  split <;> omega

end Libp2p.StreamMsOut
