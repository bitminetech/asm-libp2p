import Requirements.PBVarintRISCV64Equal
import Proofs.MplexHeaderRISCV64Equal

namespace Libp2p.PBVarint.RISCV64

open Discv5.Baseline

theorem placement_equal : PlacementClaim := fun p =>
  let shared := Libp2p.MplexHeader.RISCV64.placement_equal p
  { reference := ⟨wire_claim, shared.reference.2⟩
    abi := shared.abi
    memorySafety := shared.memorySafety
    termination := shared.termination
    concurrency := shared.concurrency
    publicTrace := shared.publicTrace
    disclosure := shared.disclosure
    timing := shared.timing
    effects := shared.effects }

theorem equal : Equal requirements := placement_equal Libp2p.MplexHeader.RISCV64.fixedPlacement

end Libp2p.PBVarint.RISCV64
