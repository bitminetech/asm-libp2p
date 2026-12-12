import Proofs.SeenDeliveredRISCV64Loop

namespace Libp2p.SeenDelivered.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord)

theorem call {p : Placement} {s : Machine} {base table query output stop : Address}
    {slots : List (BitVec 16)} (entry : Boundary p s base table query output stop slots.length)
    (records : tableAt p s table 0 slots) :
    let key := mappedBytes (p.view s) query 8
    ∃ final, ClosedExecution base stop (PeerSafe p base table query output stop slots.length)
      s (publicTrace base table query output key slots) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (membership key slots)).mem := by
  obtain ⟨t, init, stable, same, pc, cursor, count, peer⟩ := setup_prefix entry
  have scanCursor : t.regs.get? .x11 = some (table + BitVec.ofNat 64 (2 * 0)) := by simpa using cursor
  obtain ⟨final, body, finalStable, status, mem⟩ :=
    scan entry t 0 slots (Nat.zero_add _) records stable same pc scanCursor count peer
  simp only [Nat.mul_zero, BitVec.add_zero] at body
  exact ⟨final, init _ _ body, finalStable, status, mem⟩

end Libp2p.SeenDelivered.RISCV64
