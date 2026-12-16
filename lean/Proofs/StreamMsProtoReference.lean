import Requirements.StreamMsProto
import Proofs.StreamQueueReference
import Proofs.MsProtoPutReference

namespace Libp2p.StreamMsProto

theorem correct {q : Request} (v : Valid q) : Correct q := by
  refine ⟨rfl,?_,StreamQueue.correct v.queue⟩
  change (MsProtoPut.reference q.slice).length ≤ 131
  rw [(MsProtoPut.bounds v.slice).1]
  have s := v.slice.size
  unfold MsProtoPut.Request.total MsProtoPut.Request.length MsProtoPut.Request.width
  split <;> omega

end Libp2p.StreamMsProto
