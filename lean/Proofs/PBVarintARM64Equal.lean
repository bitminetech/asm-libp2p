import Requirements.PBVarintARM64Equal
import Proofs.MplexHeaderARM64Equal

namespace Libp2p.PBVarint.ARM64

open Discv5.Baseline

theorem equal : Equal requirements :=
  let shared := Libp2p.MplexHeader.ARM64.equal
  { reference := ⟨wire_claim, shared.reference.2⟩
    abi := shared.abi
    memorySafety := shared.memorySafety
    termination := shared.termination
    concurrency := shared.concurrency
    publicTrace := shared.publicTrace
    disclosure := shared.disclosure
    timing := shared.timing
    effects := shared.effects }

end Libp2p.PBVarint.ARM64
