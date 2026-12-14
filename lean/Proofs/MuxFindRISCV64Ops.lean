import Proofs.IdLessRISCV64Support
import Proofs.MuxFindRISCV64Observations
import Proofs.MuxFindRISCV64Scalar

namespace Libp2p.MuxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op7 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 7)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x17 = some y) :
    Prefix p base stop state query out q t [event base 7]
      (writeAdvanced base 7 t .x6 (x * y)) := by
  rw [← observe_quiet base 7 t (by decide)]
  apply write_prefix b live.stable live.image 7 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 7 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 7 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg17 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 14) (.Regidx 17) (.Regidx 6) x y _ l h (put6 m _)

theorem op8 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 8)
    {x y : Address} (left : t.regs.get? .x6 = some x)
    (right : t.regs.get? .x13 = some y) :
    Prefix p base stop state query out q t [event base 8]
      (writeAdvanced base 8 t .x6 (x + y)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg6 m _ (prep_read left regs (by decide))
  have h := reg13 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 6) (.Regidx 13) (.Regidx 6) x y _ l h (put6 m _)

theorem op9 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 9)
    {x y : Address} (left : t.regs.get? .x10 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 9]
      (writeAdvanced base 9 t .x7 (x + y)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 10) (.Regidx 6) (.Regidx 7) x y _ l h (put7 m _)

theorem op13 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 13)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 13]
      (writeAdvanced base 13 t .x28 (x &&& 1#64)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_andi m _ (.Regidx 28) (.Regidx 28) 1 x l (put28 m _)

end Libp2p.MuxFind.RISCV64
