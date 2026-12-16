import Proofs.ScoreDeliveryX86_64MeshUnord
import Proofs.ScoreDeliveryX86_64MeshEq
import Proofs.ScoreDeliveryX86_64MeshLt
import Proofs.ScoreDeliveryX86_64MeshGt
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

theorem meshAll (e : Boundary r b s q) (act : active q) (h : AtSite s t q (b+165) (firstMem s q) (firstFlags s q)) :
    ∃ u, Segment r b t (meshBlock b s q) u ∧
      AtSite s u q (b+211) (write (firstMem s q) (cell s.regs.rdi q+32) (capped .x86_64 q.meshCount q.meshCap))
        (accrue .x86_64 raiseBits (firstFlags s q) q.meshCount q.meshCap) := by
  cases c : fcmp binary64 (increase .x86_64 q.meshCount).1 q.meshCap
  · exact meshLt e act h c
  · exact meshEq e act h c
  · exact meshGt e act h c
  · exact meshUnord e act h c

end Libp2p.ScoreDelivery.X86_64
