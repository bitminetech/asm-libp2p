import Proofs.ShellInitRISCV64Observations
import Proofs.ShellInitRISCV64Scalar

namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op0 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 0)
    {x : Address} (left : t.regs.get? .x2 = some x)
     :
    Prefix p base stop state t [event base 0]
      (writeAdvanced base 0 t .x2 (x + 18446744073709551552#64)) := by
  rw [← observe_quiet base 0 t (by decide)]
  apply write_prefix b live.stable live.image 0 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 0 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 0 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 4032 x l
  exact put2 m _

theorem op3 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 3)
    {x : Address} (left : t.regs.get? .x2 = some x)
     :
    Prefix p base stop state t [event base 3]
      (writeAdvanced base 3 t .x11 (x + 0#64)) := by
  rw [← observe_quiet base 3 t (by decide)]
  apply write_prefix b live.stable live.image 3 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 3 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 3 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 0 x l
  exact put11 m _

theorem op12 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 12)
    {x : Address} (left : t.regs.get? .x11 = some x)
     :
    Prefix p base stop state t [event base 12]
      (writeAdvanced base 12 t .x16 (x + 40#64)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 16) 40 x l
  exact put16 m _

theorem op15 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 15)
    {x : Address} (left : t.regs.get? .x16 = some x)
     :
    Prefix p base stop state t [event base 15]
      (writeAdvanced base 15 t .x16 (x + 8#64)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 16) 8 x l
  exact put16 m _

theorem op16 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 16)
    {x : Address} (left : t.regs.get? .x17 = some x)
     :
    Prefix p base stop state t [event base 16]
      (writeAdvanced base 16 t .x17 (x + 18446744073709551615#64)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 16 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 17) (.Regidx 17) 4095 x l
  exact put17 m _

theorem op30 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 30)
    {x y : Address} (left : t.regs.get? .x11 = some x)
    (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state t [event base 30]
      (writeAdvanced base 30 t .x16 (x + y)) := by
  rw [← observe_quiet base 30 t (by decide)]
  apply write_prefix b live.stable live.image 30 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 30 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 30 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have r := reg16 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 16) (.Regidx 16) x y _ l r (put16 m _)

theorem op34 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 34)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state t [event base 34]
      (writeAdvanced base 34 t .x16 (x + y)) := by
  rw [← observe_quiet base 34 t (by decide)]
  apply write_prefix b live.stable live.image 34 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 34 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 34 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have r := reg14 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 14) (.Regidx 16) x y _ l r (put16 m _)

theorem op35 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 35)
    {x : Address} (left : t.regs.get? .x17 = some x)
     :
    Prefix p base stop state t [event base 35]
      (writeAdvanced base 35 t .x17 (x + 18446744073709551615#64)) := by
  rw [← observe_quiet base 35 t (by decide)]
  apply write_prefix b live.stable live.image 35 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 35 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 35 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 17) (.Regidx 17) 4095 x l
  exact put17 m _

theorem op40 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 40)
    {x : Address} (left : t.regs.get? .x2 = some x)
     :
    Prefix p base stop state t [event base 40]
      (writeAdvanced base 40 t .x2 (x + 64#64)) := by
  rw [← observe_quiet base 40 t (by decide)]
  apply write_prefix b live.stable live.image 40 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 40 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 40 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 64 x l
  exact put2 m _

end Libp2p.ShellInit.RISCV64
