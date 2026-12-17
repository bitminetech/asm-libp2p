import Requirements.MuxEndFrame
import Proofs.StreamKillReference
import Proofs.StreamRemoteFinReference

namespace Libp2p.MuxEndFrame

theorem outcome {q : Request} (v : Valid q) : Outcome q :=
  ⟨fun h => ⟨fun f => h.2 f.2.1, v.reason h, v.cleared h, StreamKill.outcome (v.release h)⟩,
    fun _ => StreamRemoteFin.outcome q.fin, fun h => ⟨fun a => a.1 h,fun a => a.1 h⟩⟩

end Libp2p.MuxEndFrame
