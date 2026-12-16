import Proofs.ScoreDeliveryX86_64FirstUnord
import Proofs.ScoreDeliveryX86_64FirstEq
import Proofs.ScoreDeliveryX86_64FirstLt
import Proofs.ScoreDeliveryX86_64FirstGt
namespace Libp2p.ScoreDelivery.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

open BehaviourPenalty.X86_64 (Masked stickyBits)
open X86.SoftFloat

theorem firstAll (e : Boundary r b s q) (act : active q) (h : AtSite s t q (b+108) s.mem s.mxcsr) :
    ∃ u, Segment r b t (firstBlock b s q) u ∧
      AtSite s u q (b+154) (write s.mem (cell s.regs.rdi q+24) (capped .x86_64 q.firstCount q.firstCap))
        (accrue .x86_64 raiseBits s.mxcsr q.firstCount q.firstCap) := by
  cases c : fcmp binary64 (increase .x86_64 q.firstCount).1 q.firstCap
  · exact firstLt e act h c
  · exact firstEq e act h c
  · exact firstGt e act h c
  · exact firstUnord e act h c

end Libp2p.ScoreDelivery.X86_64
