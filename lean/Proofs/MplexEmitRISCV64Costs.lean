import Proofs.MplexHeaderRISCV64Equal
import Proofs.ChunkTakeRISCV64Equal
import Requirements.MplexEmitRISCV64Equal
import Proofs.MplexEmitRISCV64Timing
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

attribute [local instance] placement

theorem childCost {p : Mapping} {v : Invocation} {x y : Machine}
    (h : Child p v x y) : ChildBound p x v := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · obtain ⟨_,_,cost,_⟩ := (MplexHeader.RISCV64.placement_equal placement).termination _ _ _ _ _ _ _ entry
    exact cost
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.RISCV64.equal.termination _ _ _ entry
    exact cost

theorem childTrace {p p' : Mapping} {v : Invocation} {x y u w : Machine}
    (h : Child p v x u) (k : Child p' v y w) : SharedTrace v p p' x y := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,px,left,_⟩ := h
  obtain ⟨_,py,right,_⟩ := k
  cases j <;> simp only [SharedTrace,Loaded,packed,Invocation.first,Invocation.second] at px py left right ⊢
  obtain ⟨_,_,_,_,trace⟩ := (MplexHeader.RISCV64.placement_equal placement).publicTrace
    _ _ _ _ _ _ _ _ _ left right (px.1.trans py.1.symm) (px.2.trans py.2.symm)
  exact trace

end Libp2p.MplexEmit.RISCV64
