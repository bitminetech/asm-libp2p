import Proofs.PeerConnsRISCV64Loop

namespace Libp2p.PeerConns.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord)

theorem call {p : Placement} {s : Machine} {base state query output stop : Address}
    {extent table : Nat} {rows : List Entry}
    (entry : Boundary p s base state query output stop extent table rows.length)
    (records : TableFrom p s state table 0 rows) :
    let key := mappedBytes (p.view s) query 8
    ∃ final, ClosedExecution base stop (PeerSafe p base state query output stop table rows.length)
      s (publicTrace base state query output key table rows) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (BitVec.ofNat 64 (reference key rows))).mem := by
  let key := mappedBytes (p.view s) query 8
  obtain ⟨start, starts, startStable, startMem, startPC,
    rState, rCursor, rCount, rKey, rTotal, rPhase⟩ := setup_prefix entry
  have regs : LoopRegisters start state (BitVec.ofNat 64 (table + 0 * stride))
      (BitVec.ofNat 64 rows.length) key 0#64 :=
    ⟨rState, rCursor, rCount, rKey, rTotal, rPhase⟩
  obtain ⟨ready, loop, readyStable, readyMem, readyPC, answer⟩ :=
    scan_execution entry rows 0 start 0#64 (Nat.zero_add _) records startStable startMem startPC regs
  obtain ⟨final, returned, finalStable, status, memory⟩ :=
    finish entry readyStable readyMem readyPC answer
  have path := starts.append loop
  refine ⟨final, ?_, finalStable, status, ?_⟩
  · simpa only [publicTrace, Nat.zero_mul, Nat.add_zero] using path (exitTrace base output) final returned
  · simpa only [BitVec.zero_add] using memory

end Libp2p.PeerConns.RISCV64
