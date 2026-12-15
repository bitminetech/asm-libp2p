import Proofs.PeerReleaseRISCV64Setup

namespace Libp2p.PeerRelease.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q)
      s (publicTrace base state query out q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s query out q).mem := by
  obtain ⟨t, start, live, inv, mem⟩ := setup b
  obtain ⟨final, run, stable, code, exactMem⟩ := clearBody b live inv (Nat.zero_add _) mem
  refine ⟨final, start _ _ run, stable, code, ?_⟩
  exact exactMem

end Libp2p.PeerRelease.RISCV64
