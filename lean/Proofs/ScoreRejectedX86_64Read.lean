import Proofs.ScoreRejectedX86_64Memory
namespace Libp2p.ScoreRejected.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Delivery} {xs : List Delivery}


theorem pop0 (e : Boundary r b s q) (h : Saved s q m) :
    peek m (slot s) = s.regs.rdi := by
  refine (kept (x:=slot s) h (fun a z => e.reserved a (asRegion.mp z))).trans ?_
  unfold spills
  exact readStored s.mem (slot s) s.regs.rdi

end Libp2p.ScoreRejected.X86_64
