import Proofs.ShellConnEventRISCV64Observations
import Proofs.ShellConnEventRISCV64Scalar

namespace Libp2p.ShellConnEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op5 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 5)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query q t [event base 5]
      (writeAdvanced base 5 t .x13 (x + y)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg14 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 14) (.Regidx 13) x y _ l h (put13 m _)

theorem op6 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 6)
    {x y : Address} (left : t.regs.get? .x12 = some x)
    (right : t.regs.get? .x13 = some y) :
    Prefix p base stop state query q t [event base 6]
      (writeAdvanced base 6 t .x12 (x - y)) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  have h := reg13 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 12) (.Regidx 13) (.Regidx 12) x y l h (put12 m _)

theorem op10 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 10)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query q t [event base 10]
      (writeAdvanced base 10 t .x13 (x + y)) := by
  rw [← observe_quiet base 10 t (by decide)]
  apply write_prefix b live.stable live.image 10 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 10 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 10 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 10) (.Regidx 13) x y _ l h (put13 m _)

theorem op11 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 11)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query q t [event base 11]
      (writeAdvanced base 11 t .x14 (x + y)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 14) (.Regidx 15) (.Regidx 14) x y _ l h (put14 m _)


end Libp2p.ShellConnEvent.RISCV64
