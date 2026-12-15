import Reference.ConnProposeMuxer

namespace Libp2p.ConnProposeMuxer

structure Valid (q : Request) : Prop where
  capacity : q.used ≤ 768
  transport : q.flags &&& 64 ≠ 0

def Outcome (q : Request) :=
  (wire q).length = 34 ∧
  (status q = 0 ↔ q.used + 34 ≤ NoiseOut.capacity) ∧
  (status q = 1 ↔ NoiseOut.capacity < q.used + 34) ∧
  (mplex q ↔ ¬yamux q ∨ q.flags &&& 128 ≠ 0)

end Libp2p.ConnProposeMuxer
