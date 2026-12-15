import Proofs.IdLessRISCV64Support
import Proofs.PromiseAddRISCV64Observations
import Proofs.PromiseAddRISCV64Scalar

namespace Libp2p.PromiseAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op5 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 5)
    {x : Address} (left : t.regs.get? .x11 = some x) :
    Prefix p base stop state query q t [event base 5]
      (writeAdvanced base 5 t .x11 (x + 56#64)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 11) 56 x l
  exact put11 m _

theorem op6 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 6)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query q t [event base 6]
      (writeAdvanced base 6 t .x13 (x + (-1#64))) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 13) (-1) x l
  exact put13 m _

theorem op12 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 12)
    {x y : Address} (left : t.regs.get? .x15 = some x)
    (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query q t [event base 12]
      (writeAdvanced base 12 t .x15 (x + y)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 16) (.Regidx 15) x y _ l h (put15 m _)

end Libp2p.PromiseAdd.RISCV64
