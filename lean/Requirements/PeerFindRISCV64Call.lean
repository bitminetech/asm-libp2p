import Models.PeerFindRISCV64
import Requirements.ByteComparisonRISCV64Equal

noncomputable section

namespace Libp2p.PeerFind.RISCV64
open LeanRV64D
open Discv5.Baseline
open Copy.RISCV64 (Event)
open Handle.RISCV64 (Machine)

def callIndex : Fin 66 := ⟨40, by decide⟩

inductive ComparatorRun (base : Address) (p : ByteComparison.RISCV64.Placement)
    (job left right out sp : Address) : List Event → Machine → Machine → Prop
  | linked {s t u : Machine} {events : List Event}
      (call : fetchedStep base callIndex s t)
      (comparator : ByteComparison.RISCV64.Observed p (compareAt base) job left right out
        (resume base) events t u) :
      ComparatorRun base p job left right out sp ((sitePC base callIndex, []) :: events) s u

end Libp2p.PeerFind.RISCV64
