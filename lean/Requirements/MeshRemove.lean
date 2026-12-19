import Reference.MeshRemove
import Requirements.ScoreMeshLeave

namespace Libp2p.MeshRemove

structure Buffers (cell topic time scoring : Word) : Prop extends ScoreMeshLeave.Buffers cell topic time scoring where
  timeApartFromTopic : topic.toNat + 456 ≤ time.toNat ∨ time.toNat + 8 ≤ topic.toNat
  scoringApartFromTopic : topic.toNat + 456 ≤ scoring.toNat ∨ scoring.toNat + 8 ≤ topic.toNat

structure Inputs (read : Word → Word) (cell topic time scoring : Word) (q : Request) : Prop where
  fields : ScoreMeshLeave.Inputs read cell topic time scoring q.departure
  count : read (topic+288) = q.mesh

end Libp2p.MeshRemove
