import Proofs.ShellDropRISCV64Observations
import Proofs.ShellDropRISCV64Scalar

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
variable {err : Address} {l : Lease}

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op4 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query err stop q l) (live : Live p s base t 4)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query err q t [event base 4]
      (writeAdvanced base 4 t .x14 (x + y)) := by
  rw [← observe_quiet base 4 t (by decide)]
  apply write_prefix b live.stable live.image 4 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 4 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 4 t writes
  have lft := reg14 m _ (prep_read left regs (by decide))
  have h := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 14) (.Regidx 15) (.Regidx 14) x y _ lft h (put14 m _)

theorem op5 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query err stop q l) (live : Live p s base t 5)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query err q t [event base 5]
      (writeAdvanced base 5 t .x13 (x - y)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have lft := reg13 m _ (prep_read left regs (by decide))
  have h := reg14 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 13) (.Regidx 14) (.Regidx 13) x y lft h (put13 m _)

theorem op10 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query err stop q l) (live : Live p s base t 10)
    {x y : Address} (left : t.regs.get? .x11 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query err q t [event base 10]
      (writeAdvanced base 10 t .x14 (x + y)) := by
  rw [← observe_quiet base 10 t (by decide)]
  apply write_prefix b live.stable live.image 10 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 10 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 10 t writes
  have lft := reg11 m _ (prep_read left regs (by decide))
  have h := reg14 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 14) (.Regidx 14) x y _ lft h (put14 m _)

theorem op11 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query err stop q l) (live : Live p s base t 11)
    {x y : Address} (left : t.regs.get? .x15 = some x)
    (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query err q t [event base 11]
      (writeAdvanced base 11 t .x15 (x + y)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have lft := reg15 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 16) (.Regidx 15) x y _ lft h (put15 m _)

theorem op22 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query err stop q l) (live : Live p s base t 22)
    (socket : t.regs.get? .x5 = some l.socket) :
    Prefix p base stop state query err q t [event base 22]
      (writeAdvanced base 22 t .x10 l.socket) := by
  rw [← observe_quiet base 22 t (by decide)]
  apply write_prefix b live.stable live.image 22 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 22 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 22 t writes
  have fd := reg5 m _ (prep_read socket regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 5) (.Regidx 10) 0 l.socket fd
  change (wX_bits (.Regidx 10) (l.socket + 0#64)).run m = _
  rw [BitVec.add_zero]
  exact put10 _ _

end Libp2p.ShellDrop.RISCV64
