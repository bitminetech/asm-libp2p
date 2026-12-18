import Requirements.QuicEmitRISCV64Equal
import Proofs.QuicEmitRISCV64Verified
import Proofs.QuicEmitRISCV64Timing
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false


theorem childCost {p : Mapping} {v : Invocation} {x y : Machine}
    (h : Child p v x y) : ChildBound v := by
  obtain ⟨b,l,stack,a,q,j⟩ := v
  obtain ⟨_,entry,_⟩ := h
  cases j <;> simp only [ChildBound,Loaded] at entry ⊢
  · simp only [QReset.RISCV64.trace, QReset.RISCV64.prefixTrace, QReset.RISCV64.suffixTrace, QEvent.RISCV64.path, QEvent.RISCV64.trace,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [QEvent.RISCV64.trace, QEvent.RISCV64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [StreamHandle.RISCV64.trace, StreamHandle.RISCV64.beforeCall, StreamHandle.RISCV64.afterCall, Handle.RISCV64.path,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · simp only [ShellRoom.RISCV64.publicTrace, ShellRoom.RISCV64.executionPath,
      List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    all_goals repeat' first | decide | split | simp only [List.length_map,List.length_cons,List.length_nil,List.length_range]
  · obtain ⟨_,_,cost,_⟩ := ChunkTake.RISCV64.equal.termination _ _ _ entry
    exact cost

end Libp2p.QuicEmit.RISCV64
