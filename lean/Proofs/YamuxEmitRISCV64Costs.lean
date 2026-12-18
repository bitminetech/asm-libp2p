import Proofs.YamuxEmitRISCV64Bridge
import Requirements.YamuxEmitRISCV64Equal
import Proofs.YamuxEmitRISCV64Timing
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem childCost {p : Mapping} {v : Invocation} {x y : Machine}
    (h : Child p v x y) : ChildBound v := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · change 25 ≤ 64
    decide
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.RISCV64.equal.termination _ _ _ entry
    exact cost

end Libp2p.YamuxEmit.RISCV64
