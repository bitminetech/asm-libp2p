import Requirements.IdxAddRISCV64Equal
import Proofs.IdxAddRISCV64Loop
import Proofs.IdxAddRISCV64Rounds
import Proofs.IdxAddRISCV64Return

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.MuxRst.RISCV64 (patchU32)

theorem EntryBoundary.selected {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} {cells : Cells} (entry : EntryBoundary p s base state query stop q cells) :
    Boundary p s base state query (resultAt state q cells) stop q.slots :=
  entry.native _ entry.inputs.valid.search.last.2.1

theorem call {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} {cells : Cells} (entry : EntryBoundary p s base state query stop q cells) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query (resultAt state q cells) stop q.slots)
      s (publicTrace base state query q cells) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchU32 s (p.physical (resultAt state q cells)) (answer q cells)).mem := by
  have b := entry.selected
  have inputs := entry.inputs
  obtain ⟨t, first, live, regs⟩ := setup b inputs
  obtain ⟨u, y, second, next, reduced⟩ :=
    rounds b inputs (n := 64) live regs inputs.valid.positive (by decide)
  rw [reduce_hash q.hash inputs.valid.positive] at reduced
  obtain ⟨v, inc, ready, initial⟩ := prepare b inputs next reduced
  obtain ⟨w, loop, found, ptr, value⟩ := scan b inputs ready initial inputs.valid.search
  obtain ⟨final, returned, stable, status, memory⟩ :=
    finish b found.stable found.same found.pc ptr value
  refine ⟨final, ?_, stable, status, ?_⟩
  · exact first _ _ (second _ _ (inc _ _ (loop _ _ returned)))
  · simpa only [answer, reference, if_true] using memory

end Libp2p.IdxAdd.RISCV64
