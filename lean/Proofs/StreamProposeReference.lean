import Proofs.StreamMsOutReference
import Proofs.StreamMsProtoReference
import Requirements.StreamPropose

namespace Libp2p.StreamPropose

theorem correct {q : Request} (v : Valid q) : Correct q := by
  unfold Correct
  split
  · exact StreamMsOut.correct (v.gossip ‹_›).2
  · exact StreamMsProto.correct (v.app ‹_›).1

end Libp2p.StreamPropose
