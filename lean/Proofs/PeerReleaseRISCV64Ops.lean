import Proofs.IdLessRISCV64Support
import Proofs.PeerReleaseRISCV64Observations
import Proofs.PeerReleaseRISCV64Scalar

namespace Libp2p.PeerRelease.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op5 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 5)
    {x : Address} (left : t.regs.get? .x11 = some x) :
    Prefix p base stop state query out q t [event base 5]
      (writeAdvanced base 5 t .x11 (x + 8#64)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 11) 8 x l
  exact put11 m _

theorem op6 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 6)
    {x : Address} (left : t.regs.get? .x12 = some x) :
    Prefix p base stop state query out q t [event base 6]
      (writeAdvanced base 6 t .x12 (x + 1#64)) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 12) (.Regidx 12) 1 x l
  exact put12 m _

end Libp2p.PeerRelease.RISCV64
