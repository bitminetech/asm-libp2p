import Proofs.KeepOutboundRISCV64Memory

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}

theorem closed_move (e : Entry c p s saved) (live : Live c p s t i)
    (src dst : GPR) (shape : (siteAt i).scalar = .RTYPE (.Regidx src.idx, .Regidx 0, .Regidx dst.idx, .ADD))
    {x : Address} (reg : src.get t x) (silent : (eventAt c i).data = none) :
    ClosedStep c p i t (advance c.base i t dst x) := by
  apply closed_register e live dst x
  · intro writes _
    rw [shape]
    exact ShellSize.RISCV64.execute_add _ _ _ _ (0#64) x _ (zero_read _)
      (GPR.read (prepare_get (peer_get reg writes))) (by rw [BitVec.zero_add];exact dst.write _ x)
  · intro writes
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])

end Libp2p.KeepOutbound.RISCV64
