import Proofs.PeerOtherRISCV64Loop

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord)

theorem call {p : Placement} {s : Machine} {base state query output stop : Address}
    {extent table exclude : Nat} {rows : List Entry}
    (entry : Boundary p s base state query output stop extent table rows.length)
    (records : TableFrom p s state table 0 rows)
    (exclusion : ∃ index : Fin rows.length, exclude = table + index.val * stride ∧
      mappedBytes (p.view s) (query + 8#64) 8 = BitVec.ofNat 64 exclude) :
    let key := mappedBytes (p.view s) query 8
    ∃ final, ClosedExecution base stop (PeerSafe p base state query output stop table rows.length)
      s (publicTrace base state query output key exclude table rows) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (BitVec.ofNat 64 (reference key exclude table rows))).mem := by
  let key := mappedBytes (p.view s) query 8
  obtain ⟨excludedIndex, tableOffset, queryOffset⟩ := exclusion
  have allowed : exclude < 2^64 := by
    have addressFit := (record_bounds entry.geometry excludedIndex.isLt).2.2.2
    omega
  obtain ⟨start, starts, startStable, startMem, startPC,
    rState, rCursor, rCount, rKey, rExclude, rPhase⟩ := setup_prefix entry
  have regs : LoopRegisters start state (BitVec.ofNat 64 (table + 0 * stride))
      (BitVec.ofNat 64 rows.length) key (BitVec.ofNat 64 exclude) :=
    ⟨rState, rCursor, rCount, rKey, rExclude.trans (congrArg some queryOffset), rPhase⟩
  obtain ⟨ready, loop, readyStable, readyMem, readyPC, answer⟩ :=
    scan_execution entry allowed rows 0 start (Nat.zero_add _) records startStable startMem startPC regs
  obtain ⟨final, returned, finalStable, status, memory⟩ :=
    finish entry readyStable readyMem readyPC answer
  have path := starts.append loop
  refine ⟨final, ?_, finalStable, status, ?_⟩
  · simpa only [publicTrace, Nat.zero_mul, Nat.add_zero] using path (exitTrace base output) final returned
  · simpa only [Nat.zero_mul, Nat.add_zero, search_reference] using memory

end Libp2p.PeerOther.RISCV64
