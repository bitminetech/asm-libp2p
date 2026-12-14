import Proofs.OnDatagramRISCV64Observations
import Proofs.OnDatagramRISCV64Scalar

namespace Libp2p.OnDatagram.RISCV64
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

theorem op8 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 8)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query q t [event base 8]
      (writeAdvanced base 8 t .x13 (x + y)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 10) (.Regidx 13) x y _ l h (put13 m _)

theorem op9 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 9)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query q t [event base 9]
      (writeAdvanced base 9 t .x14 (x + y)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 14) (.Regidx 15) (.Regidx 14) x y _ l h (put14 m _)

theorem op15 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 15)
    {x y : Address} (left : t.regs.get? .x11 = some x)
    (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query q t [event base 15]
      (writeAdvanced base 15 t .x17 (x + y)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have h := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 12) (.Regidx 17) x y _ l h (put17 m _)

theorem op17 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 17)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query q t [event base 17]
      (writeAdvanced base 17 t .x16 (x + y)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 12) (.Regidx 16) x y _ l h (put16 m _)

theorem op19 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 19)
    {x : Address} (left : t.regs.get? .x12 = some x) :
    Prefix p base stop state query q t [event base 19]
      (writeAdvanced base 19 t .x12 (x + 8#64)) := by
  rw [← observe_quiet base 19 t (by decide)]
  apply write_prefix b live.stable live.image 19 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 19 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 19 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 12) (.Regidx 12) 8 x l
  exact put12 m _


end Libp2p.OnDatagram.RISCV64
