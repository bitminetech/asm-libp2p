import Proofs.GSRpcRISCV64Reserve
import Proofs.GSRpcRISCV64Lengths
import Proofs.GSRpcRISCV64Start
noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem beforeRun (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (before c) u ∧ Staged c p s u := by
  obtain ⟨_,p0,h0⟩ := beginHeader e
  obtain ⟨_,p1,h1⟩ := innerLoop e (encoding c.q.length) h0
  rw [bodyEq e.valid] at h1
  obtain ⟨_,p2,h2⟩ := saveBodyRun e h1
  obtain ⟨_,p3,h3⟩ := outerLoop e (encoding (body c.q)) h2
  rw [totalEq] at h3
  obtain ⟨u,p4,h4⟩ := reserveRun e h3
  exact ⟨u,(((p0.append p1).append p2).append p3).append p4,h4⟩

end Libp2p.GSRpc.RISCV64
