import Proofs.ShellUdpReadRISCV64Ops
import Proofs.ShellRoomRISCV64Steps
import Proofs.ShellListenRISCV64Observations
import Proofs.ShellListenRISCV64Scalar

namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 9200
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

theorem op0 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 0)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 0]
      (writeAdvanced base 0 t .x2 (x + 18446744073709551408#64)) := by
  rw [← observe_quiet base 0 t (by decide)]
  apply write_prefix b live.stable live.image 0 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 0 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 0 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 3888 x l
  exact put2 m _

theorem op8 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 8)
    {y : Address} (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 8]
      (writeAdvanced base 8 t .x9 (0#64 + y)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x9 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := read_x0 m
  have r := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 10) (.Regidx 9) 0#64 y _ l r (put9 m _)

theorem op9 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 9)
    {y : Address} (right : t.regs.get? .x11 = some y) :
    Prefix p base stop state t [event base 9]
      (writeAdvanced base 9 t .x18 (0#64 + y)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x18 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := read_x0 m
  have r := reg11 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 11) (.Regidx 18) 0#64 y _ l r (put18 m _)

theorem op10 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 10)
    {y : Address} (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state t [event base 10]
      (writeAdvanced base 10 t .x19 (0#64 + y)) := by
  rw [← observe_quiet base 10 t (by decide)]
  apply write_prefix b live.stable live.image 10 live.pc .x19 _ (by decide)
  intro writes _
  let m := prepared base 10 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 10 t writes
  have l := read_x0 m
  have r := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 12) (.Regidx 19) 0#64 y _ l r (put19 m _)

theorem op17 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 17)
     :
    Prefix p base stop state t [event base 17]
      (writeAdvanced base 17 t .x21 (0#64 + 22#64)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 21) 22 0#64 l
  exact put21 m _

theorem op18 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 18)
     :
    Prefix p base stop state t [event base 18]
      (writeAdvanced base 18 t .x6 (0#64 + 4#64)) := by
  rw [← observe_quiet base 18 t (by decide)]
  apply write_prefix b live.stable live.image 18 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 18 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 6) 4 0#64 l
  exact put6 m _

theorem op21 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 21)
     :
    Prefix p base stop state t [event base 21]
      (writeAdvanced base 21 t .x10 (0#64 + 2#64)) := by
  rw [← observe_quiet base 21 t (by decide)]
  apply write_prefix b live.stable live.image 21 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 21 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 2 0#64 l
  exact put10 m _

theorem op22 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 22)
     :
    Prefix p base stop state t [event base 22]
      (writeAdvanced base 22 t .x6 (0#64 + 6#64)) := by
  rw [← observe_quiet base 22 t (by decide)]
  apply write_prefix b live.stable live.image 22 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 22 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 6) 6 0#64 l
  exact put6 m _

theorem op24 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 24)
     :
    Prefix p base stop state t [event base 24]
      (writeAdvanced base 24 t .x10 (0#64 + 10#64)) := by
  rw [← observe_quiet base 24 t (by decide)]
  apply write_prefix b live.stable live.image 24 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 24 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 10 0#64 l
  exact put10 m _

theorem op25 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 25)
    {y : Address} (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 25]
      (writeAdvanced base 25 t .x20 (0#64 + y)) := by
  rw [← observe_quiet base 25 t (by decide)]
  apply write_prefix b live.stable live.image 25 live.pc .x20 _ (by decide)
  intro writes _
  let m := prepared base 25 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 25 t writes
  have l := read_x0 m
  have r := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 10) (.Regidx 20) 0#64 y _ l r (put20 m _)

theorem op26 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 26)
     :
    Prefix p base stop state t [event base 26]
      (writeAdvanced base 26 t .x11 (528384#64)) := by
  rw [← observe_quiet base 26 t (by decide)]
  apply write_prefix b live.stable live.image 26 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 26 (applyPeerWrites t writes)
  exact ShellSize.RISCV64.execute_lui m (.Regidx 11) 129 _ (put11 m _)

theorem op27 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 27)
    {x : Address} (left : t.regs.get? .x11 = some x)  :
    Prefix p base stop state t [event base 27]
      (writeAdvanced base 27 t .x11 (x + 18446744073709549569#64)) := by
  rw [← observe_quiet base 27 t (by decide)]
  apply write_prefix b live.stable live.image 27 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 27 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 27 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 11) 2049 x l
  exact put11 m _

theorem op28 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 28)
     :
    Prefix p base stop state t [event base 28]
      (writeAdvanced base 28 t .x12 (0#64 + 0#64)) := by
  rw [← observe_quiet base 28 t (by decide)]
  apply write_prefix b live.stable live.image 28 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 28 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 12) 0 0#64 l
  exact put12 m _

theorem op29 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 29)
     :
    Prefix p base stop state t [event base 29]
      (writeAdvanced base 29 t .x17 (0#64 + 198#64)) := by
  rw [← observe_quiet base 29 t (by decide)]
  apply write_prefix b live.stable live.image 29 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 29 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 198 0#64 l
  exact put17 m _

theorem op32 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 32)
    {y : Address} (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 32]
      (writeAdvanced base 32 t .x22 (0#64 + y)) := by
  rw [← observe_quiet base 32 t (by decide)]
  apply write_prefix b live.stable live.image 32 live.pc .x22 _ (by decide)
  intro writes _
  let m := prepared base 32 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 32 t writes
  have l := read_x0 m
  have r := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 10) (.Regidx 22) 0#64 y _ l r (put22 m _)

theorem op33 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 33)
    {y : Address} (right : t.regs.get? .x22 = some y) :
    Prefix p base stop state t [event base 33]
      (writeAdvanced base 33 t .x10 (0#64 + y)) := by
  rw [← observe_quiet base 33 t (by decide)]
  apply write_prefix b live.stable live.image 33 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 33 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 33 t writes
  have l := read_x0 m
  have r := reg22 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 22) (.Regidx 10) 0#64 y _ l r (put10 m _)

theorem op34 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 34)
     :
    Prefix p base stop state t [event base 34]
      (writeAdvanced base 34 t .x11 (0#64 + 1#64)) := by
  rw [← observe_quiet base 34 t (by decide)]
  apply write_prefix b live.stable live.image 34 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 34 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 11) 1 0#64 l
  exact put11 m _

theorem op35 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 35)
     :
    Prefix p base stop state t [event base 35]
      (writeAdvanced base 35 t .x12 (0#64 + 2#64)) := by
  rw [← observe_quiet base 35 t (by decide)]
  apply write_prefix b live.stable live.image 35 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 35 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 12) 2 0#64 l
  exact put12 m _

theorem op36 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 36)
     :
    Prefix p base stop state t [event base 36]
      (writeAdvanced base 36 t .x5 (0#64 + 1#64)) := by
  rw [← observe_quiet base 36 t (by decide)]
  apply write_prefix b live.stable live.image 36 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 36 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 1 0#64 l
  exact put5 m _

theorem op38 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 38)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 38]
      (writeAdvanced base 38 t .x13 (x + 200#64)) := by
  rw [← observe_quiet base 38 t (by decide)]
  apply write_prefix b live.stable live.image 38 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 38 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 38 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 13) 200 x l
  exact put13 m _

theorem op39 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 39)
     :
    Prefix p base stop state t [event base 39]
      (writeAdvanced base 39 t .x14 (0#64 + 4#64)) := by
  rw [← observe_quiet base 39 t (by decide)]
  apply write_prefix b live.stable live.image 39 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 39 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 14) 4 0#64 l
  exact put14 m _

theorem op40 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 40)
     :
    Prefix p base stop state t [event base 40]
      (writeAdvanced base 40 t .x17 (0#64 + 208#64)) := by
  rw [← observe_quiet base 40 t (by decide)]
  apply write_prefix b live.stable live.image 40 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 40 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 208 0#64 l
  exact put17 m _

theorem op42 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 42)
     :
    Prefix p base stop state t [event base 42]
      (writeAdvanced base 42 t .x5 (0#64 + 10#64)) := by
  rw [← observe_quiet base 42 t (by decide)]
  apply write_prefix b live.stable live.image 42 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 42 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 10 0#64 l
  exact put5 m _

theorem op44 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 44)
    {y : Address} (right : t.regs.get? .x22 = some y) :
    Prefix p base stop state t [event base 44]
      (writeAdvanced base 44 t .x10 (0#64 + y)) := by
  rw [← observe_quiet base 44 t (by decide)]
  apply write_prefix b live.stable live.image 44 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 44 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 44 t writes
  have l := read_x0 m
  have r := reg22 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 22) (.Regidx 10) 0#64 y _ l r (put10 m _)

theorem op45 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 45)
     :
    Prefix p base stop state t [event base 45]
      (writeAdvanced base 45 t .x11 (0#64 + 41#64)) := by
  rw [← observe_quiet base 45 t (by decide)]
  apply write_prefix b live.stable live.image 45 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 45 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 11) 41 0#64 l
  exact put11 m _

theorem op46 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 46)
     :
    Prefix p base stop state t [event base 46]
      (writeAdvanced base 46 t .x12 (0#64 + 26#64)) := by
  rw [← observe_quiet base 46 t (by decide)]
  apply write_prefix b live.stable live.image 46 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 46 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 12) 26 0#64 l
  exact put12 m _

theorem op47 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 47)
     :
    Prefix p base stop state t [event base 47]
      (writeAdvanced base 47 t .x5 (0#64 + 1#64)) := by
  rw [← observe_quiet base 47 t (by decide)]
  apply write_prefix b live.stable live.image 47 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 47 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 1 0#64 l
  exact put5 m _

theorem op49 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 49)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 49]
      (writeAdvanced base 49 t .x13 (x + 200#64)) := by
  rw [← observe_quiet base 49 t (by decide)]
  apply write_prefix b live.stable live.image 49 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 49 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 49 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 13) 200 x l
  exact put13 m _

theorem op50 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 50)
     :
    Prefix p base stop state t [event base 50]
      (writeAdvanced base 50 t .x14 (0#64 + 4#64)) := by
  rw [← observe_quiet base 50 t (by decide)]
  apply write_prefix b live.stable live.image 50 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 50 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 14) 4 0#64 l
  exact put14 m _

theorem op51 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 51)
     :
    Prefix p base stop state t [event base 51]
      (writeAdvanced base 51 t .x17 (0#64 + 208#64)) := by
  rw [← observe_quiet base 51 t (by decide)]
  apply write_prefix b live.stable live.image 51 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 51 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 208 0#64 l
  exact put17 m _

theorem op53 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 53)
    {x : Address} (left : t.regs.get? .x18 = some x)  :
    Prefix p base stop state t [event base 53]
      (writeAdvanced base 53 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 53 t (by decide)]
  apply write_prefix b live.stable live.image 53 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 53 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 53 t writes
  have l := reg18 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 18) (.Regidx 10) 0 x l
  exact put10 m _

theorem op54 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 54)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 54]
      (writeAdvanced base 54 t .x11 (x + 64#64)) := by
  rw [← observe_quiet base 54 t (by decide)]
  apply write_prefix b live.stable live.image 54 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 54 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 54 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 64 x l
  exact put11 m _

theorem op55 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 55)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 55]
      (writeAdvanced base 55 t .x12 (x + 192#64)) := by
  rw [← observe_quiet base 55 t (by decide)]
  apply write_prefix b live.stable live.image 55 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 55 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 55 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 12) 192 x l
  exact put12 m _

theorem op57 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 57)
    {x : Address} (left : t.regs.get? .x22 = some x)  :
    Prefix p base stop state t [event base 57]
      (writeAdvanced base 57 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 57 t (by decide)]
  apply write_prefix b live.stable live.image 57 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 57 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 57 t writes
  have l := reg22 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 22) (.Regidx 10) 0 x l
  exact put10 m _

theorem op58 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 58)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 58]
      (writeAdvanced base 58 t .x11 (x + 64#64)) := by
  rw [← observe_quiet base 58 t (by decide)]
  apply write_prefix b live.stable live.image 58 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 58 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 58 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 64 x l
  exact put11 m _

theorem op60 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 60)
     :
    Prefix p base stop state t [event base 60]
      (writeAdvanced base 60 t .x17 (0#64 + 200#64)) := by
  rw [← observe_quiet base 60 t (by decide)]
  apply write_prefix b live.stable live.image 60 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 60 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 200 0#64 l
  exact put17 m _

theorem op63 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 63)
    {x : Address} (left : t.regs.get? .x22 = some x)  :
    Prefix p base stop state t [event base 63]
      (writeAdvanced base 63 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 63 t (by decide)]
  apply write_prefix b live.stable live.image 63 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 63 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 63 t writes
  have l := reg22 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 22) (.Regidx 10) 0 x l
  exact put10 m _

theorem op64 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 64)
     :
    Prefix p base stop state t [event base 64]
      (writeAdvanced base 64 t .x11 (0#64 + 1024#64)) := by
  rw [← observe_quiet base 64 t (by decide)]
  apply write_prefix b live.stable live.image 64 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 64 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 11) 1024 0#64 l
  exact put11 m _

theorem op65 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 65)
     :
    Prefix p base stop state t [event base 65]
      (writeAdvanced base 65 t .x17 (0#64 + 201#64)) := by
  rw [← observe_quiet base 65 t (by decide)]
  apply write_prefix b live.stable live.image 65 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 65 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 201 0#64 l
  exact put17 m _

theorem op68 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 68)
     :
    Prefix p base stop state t [event base 68]
      (writeAdvanced base 68 t .x5 (0#64 + 128#64)) := by
  rw [← observe_quiet base 68 t (by decide)]
  apply write_prefix b live.stable live.image 68 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 68 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 128 0#64 l
  exact put5 m _

theorem op70 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 70)
    {x : Address} (left : t.regs.get? .x22 = some x)  :
    Prefix p base stop state t [event base 70]
      (writeAdvanced base 70 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 70 t (by decide)]
  apply write_prefix b live.stable live.image 70 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 70 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 70 t writes
  have l := reg22 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 22) (.Regidx 10) 0 x l
  exact put10 m _

theorem op71 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 71)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 71]
      (writeAdvanced base 71 t .x11 (x + 64#64)) := by
  rw [← observe_quiet base 71 t (by decide)]
  apply write_prefix b live.stable live.image 71 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 71 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 71 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 64 x l
  exact put11 m _

theorem op72 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 72)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 72]
      (writeAdvanced base 72 t .x12 (x + 192#64)) := by
  rw [← observe_quiet base 72 t (by decide)]
  apply write_prefix b live.stable live.image 72 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 72 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 72 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 12) 192 x l
  exact put12 m _

theorem op73 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 73)
     :
    Prefix p base stop state t [event base 73]
      (writeAdvanced base 73 t .x17 (0#64 + 204#64)) := by
  rw [← observe_quiet base 73 t (by decide)]
  apply write_prefix b live.stable live.image 73 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 73 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 204 0#64 l
  exact put17 m _

theorem op76 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 76)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 76]
      (writeAdvanced base 76 t .x10 (x + 64#64)) := by
  rw [← observe_quiet base 76 t (by decide)]
  apply write_prefix b live.stable live.image 76 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 76 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 76 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 10) 64 x l
  exact put10 m _

theorem op77 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 77)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 77]
      (writeAdvanced base 77 t .x11 (x + 192#64)) := by
  rw [← observe_quiet base 77 t (by decide)]
  apply write_prefix b live.stable live.image 77 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 77 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 77 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 192 x l
  exact put11 m _

theorem op78 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 78)
    {x : Address} (left : t.regs.get? .x19 = some x)  :
    Prefix p base stop state t [event base 78]
      (writeAdvanced base 78 t .x12 (x + 8#64)) := by
  rw [← observe_quiet base 78 t (by decide)]
  apply write_prefix b live.stable live.image 78 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 78 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 78 t writes
  have l := reg19 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 19) (.Regidx 12) 8 x l
  exact put12 m _

theorem op81 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 81)
    {x : Address} (left : t.regs.get? .x9 = some x)  :
    Prefix p base stop state t [event base 81]
      (writeAdvanced base 81 t .x6 (x + 40#64)) := by
  rw [← observe_quiet base 81 t (by decide)]
  apply write_prefix b live.stable live.image 81 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 81 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 81 t writes
  have l := reg9 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 9) (.Regidx 6) 40 x l
  exact put6 m _

theorem op82 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 82)
    {x : Address} (left : t.regs.get? .x5 = some x)  :
    Prefix p base stop state t [event base 82]
      (writeAdvanced base 82 t .x7 (x <<< (3 : Nat))) := by
  rw [← observe_quiet base 82 t (by decide)]
  apply write_prefix b live.stable live.image 82 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 82 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 82 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  exact ShellUdpRead.RISCV64.execute_slli3 m _ (.Regidx 5) (.Regidx 7) x l (put7 m _)

theorem op83 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 83)
    {x : Address} (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    Prefix p base stop state t [event base 83]
      (writeAdvanced base 83 t .x6 (x + y)) := by
  rw [← observe_quiet base 83 t (by decide)]
  apply write_prefix b live.stable live.image 83 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 83 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 83 t writes
  have l := reg6 m _ (prep_read left regs (by decide))
  have r := reg7 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 6) (.Regidx 7) (.Regidx 6) x y _ l r (put6 m _)

theorem op85 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 85)
    {x : Address} (left : t.regs.get? .x5 = some x)  :
    Prefix p base stop state t [event base 85]
      (writeAdvanced base 85 t .x5 (x + 1#64)) := by
  rw [← observe_quiet base 85 t (by decide)]
  apply write_prefix b live.stable live.image 85 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 85 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 85 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 5) (.Regidx 5) 1 x l
  exact put5 m _

theorem op88 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 88)
    {y : Address} (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 88]
      (writeAdvanced base 88 t .x21 (0#64 - y)) := by
  rw [← observe_quiet base 88 t (by decide)]
  apply write_prefix b live.stable live.image 88 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 88 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 88 t writes
  have l := read_x0 m
  have r := reg10 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 0) (.Regidx 10) (.Regidx 21) 0#64 y l r (put21 m _)

theorem op90 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 90)
    {y : Address} (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 90]
      (writeAdvanced base 90 t .x21 (0#64 - y)) := by
  rw [← observe_quiet base 90 t (by decide)]
  apply write_prefix b live.stable live.image 90 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 90 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 90 t writes
  have l := read_x0 m
  have r := reg10 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 0) (.Regidx 10) (.Regidx 21) 0#64 y l r (put21 m _)

theorem op91 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 91)
    {x : Address} (left : t.regs.get? .x22 = some x)  :
    Prefix p base stop state t [event base 91]
      (writeAdvanced base 91 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 91 t (by decide)]
  apply write_prefix b live.stable live.image 91 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 91 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 91 t writes
  have l := reg22 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 22) (.Regidx 10) 0 x l
  exact put10 m _

theorem op92 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 92)
     :
    Prefix p base stop state t [event base 92]
      (writeAdvanced base 92 t .x17 (0#64 + 57#64)) := by
  rw [← observe_quiet base 92 t (by decide)]
  apply write_prefix b live.stable live.image 92 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 92 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 57 0#64 l
  exact put17 m _

theorem op95 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 95)
     :
    Prefix p base stop state t [event base 95]
      (writeAdvanced base 95 t .x10 (0#64 + 0#64)) := by
  rw [← observe_quiet base 95 t (by decide)]
  apply write_prefix b live.stable live.image 95 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 95 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 0 0#64 l
  exact put10 m _

theorem op103 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 103)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 103]
      (writeAdvanced base 103 t .x2 (x + 208#64)) := by
  rw [← observe_quiet base 103 t (by decide)]
  apply write_prefix b live.stable live.image 103 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 103 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 103 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 208 x l
  exact put2 m _

end Libp2p.ShellListen.RISCV64
