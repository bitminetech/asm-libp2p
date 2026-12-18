import Proofs.ShellRoomRISCV64Steps
import Proofs.ShellAcceptPendingRISCV64Observations
import Proofs.ShellAcceptPendingRISCV64Scalar

namespace Libp2p.ShellAcceptPending.RISCV64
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
    {x : Address} (left : t.regs.get? .x10 = some x)  :
    Prefix p base stop state t [event base 8]
      (writeAdvanced base 8 t .x9 (x + 0#64)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x9 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 9) 0 x l
  exact put9 m _

theorem op9 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 9)
    {x : Address} (left : t.regs.get? .x11 = some x)  :
    Prefix p base stop state t [event base 9]
      (writeAdvanced base 9 t .x18 (x + 0#64)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x18 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 18) 0 x l
  exact put18 m _

theorem op14 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 14)
    {x : Address} (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 14]
      (writeAdvanced base 14 t .x5 (x - y)) := by
  rw [← observe_quiet base 14 t (by decide)]
  apply write_prefix b live.stable live.image 14 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 14 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 14 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  have r := reg6 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 5) (.Regidx 6) (.Regidx 5) x y l r (put5 m _)

theorem op15 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 15)
    {x : Address} (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    Prefix p base stop state t [event base 15]
      (writeAdvanced base 15 t .x5 (x - y)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  have r := reg7 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 5) (.Regidx 7) (.Regidx 5) x y l r (put5 m _)

theorem op16 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 16)
     :
    Prefix p base stop state t [event base 16]
      (writeAdvanced base 16 t .x28 (0#64 + 56#64)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 28) 56 0#64 l
  exact put28 m _

theorem op18 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 18)
    {x : Address} (left : t.regs.get? .x18 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 18]
      (writeAdvanced base 18 t .x21 (x + y)) := by
  rw [← observe_quiet base 18 t (by decide)]
  apply write_prefix b live.stable live.image 18 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 18 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 18 t writes
  have l := reg18 m _ (prep_read left regs (by decide))
  have r := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 18) (.Regidx 6) (.Regidx 21) x y _ l r (put21 m _)

theorem op19 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 19)
    {x : Address} (left : t.regs.get? .x21 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    Prefix p base stop state t [event base 19]
      (writeAdvanced base 19 t .x21 (x + y)) := by
  rw [← observe_quiet base 19 t (by decide)]
  apply write_prefix b live.stable live.image 19 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 19 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 19 t writes
  have l := reg21 m _ (prep_read left regs (by decide))
  have r := reg7 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 21) (.Regidx 7) (.Regidx 21) x y _ l r (put21 m _)

theorem op20 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 20)
    {x : Address} (left : t.regs.get? .x9 = some x)  :
    Prefix p base stop state t [event base 20]
      (writeAdvanced base 20 t .x20 (x + 136#64)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x20 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 20 t writes
  have l := reg9 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 9) (.Regidx 20) 136 x l
  exact put20 m _

theorem op21 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 21)
     :
    Prefix p base stop state t [event base 21]
      (writeAdvanced base 21 t .x22 (0#64 + 16#64)) := by
  rw [← observe_quiet base 21 t (by decide)]
  apply write_prefix b live.stable live.image 21 live.pc .x22 _ (by decide)
  intro writes _
  let m := prepared base 21 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 22) 16 0#64 l
  exact put22 m _

theorem op23 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 23)
     :
    Prefix p base stop state t [event base 23]
      (writeAdvanced base 23 t .x6 (0#64 + 18446744073709551615#64)) := by
  rw [← observe_quiet base 23 t (by decide)]
  apply write_prefix b live.stable live.image 23 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 23 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 6) 4095 0#64 l
  exact put6 m _

theorem op25 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 25)
    {x : Address} (left : t.regs.get? .x20 = some x)  :
    Prefix p base stop state t [event base 25]
      (writeAdvanced base 25 t .x20 (x + 8#64)) := by
  rw [← observe_quiet base 25 t (by decide)]
  apply write_prefix b live.stable live.image 25 live.pc .x20 _ (by decide)
  intro writes _
  let m := prepared base 25 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 25 t writes
  have l := reg20 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 20) (.Regidx 20) 8 x l
  exact put20 m _

theorem op26 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 26)
    {x : Address} (left : t.regs.get? .x22 = some x)  :
    Prefix p base stop state t [event base 26]
      (writeAdvanced base 26 t .x22 (x + 18446744073709551615#64)) := by
  rw [← observe_quiet base 26 t (by decide)]
  apply write_prefix b live.stable live.image 26 live.pc .x22 _ (by decide)
  intro writes _
  let m := prepared base 26 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 26 t writes
  have l := reg22 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 22) (.Regidx 22) 4095 x l
  exact put22 m _

theorem op29 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 29)
     :
    Prefix p base stop state t [event base 29]
      (writeAdvanced base 29 t .x5 (0#64 + 128#64)) := by
  rw [← observe_quiet base 29 t (by decide)]
  apply write_prefix b live.stable live.image 29 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 29 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 128 0#64 l
  exact put5 m _

theorem op31 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 31)
    {x : Address} (left : t.regs.get? .x19 = some x)  :
    Prefix p base stop state t [event base 31]
      (writeAdvanced base 31 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 31 t (by decide)]
  apply write_prefix b live.stable live.image 31 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 31 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 31 t writes
  have l := reg19 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 19) (.Regidx 10) 0 x l
  exact put10 m _

theorem op32 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 32)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 32]
      (writeAdvanced base 32 t .x11 (x + 64#64)) := by
  rw [← observe_quiet base 32 t (by decide)]
  apply write_prefix b live.stable live.image 32 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 32 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 32 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 64 x l
  exact put11 m _

theorem op33 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 33)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 33]
      (writeAdvanced base 33 t .x12 (x + 192#64)) := by
  rw [← observe_quiet base 33 t (by decide)]
  apply write_prefix b live.stable live.image 33 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 33 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 33 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 12) 192 x l
  exact put12 m _

theorem op34 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 34)
     :
    Prefix p base stop state t [event base 34]
      (writeAdvanced base 34 t .x13 (528384#64)) := by
  rw [← observe_quiet base 34 t (by decide)]
  apply write_prefix b live.stable live.image 34 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 34 (applyPeerWrites t writes)
  exact ShellSize.RISCV64.execute_lui m (.Regidx 13) 129 _ (put13 m _)

theorem op35 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 35)
    {x : Address} (left : t.regs.get? .x13 = some x)  :
    Prefix p base stop state t [event base 35]
      (writeAdvanced base 35 t .x13 (x + 18446744073709549568#64)) := by
  rw [← observe_quiet base 35 t (by decide)]
  apply write_prefix b live.stable live.image 35 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 35 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 35 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 13) 2048 x l
  exact put13 m _

theorem op36 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 36)
     :
    Prefix p base stop state t [event base 36]
      (writeAdvanced base 36 t .x17 (0#64 + 242#64)) := by
  rw [← observe_quiet base 36 t (by decide)]
  apply write_prefix b live.stable live.image 36 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 36 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 242 0#64 l
  exact put17 m _

theorem op39 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 39)
    {x : Address} (left : t.regs.get? .x10 = some x)  :
    Prefix p base stop state t [event base 39]
      (writeAdvanced base 39 t .x22 (x + 0#64)) := by
  rw [← observe_quiet base 39 t (by decide)]
  apply write_prefix b live.stable live.image 39 live.pc .x22 _ (by decide)
  intro writes _
  let m := prepared base 39 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 39 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 22) 0 x l
  exact put22 m _

theorem op40 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 40)
     :
    Prefix p base stop state t [event base 40]
      (writeAdvanced base 40 t .x11 (0#64 + 6#64)) := by
  rw [← observe_quiet base 40 t (by decide)]
  apply write_prefix b live.stable live.image 40 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 40 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 11) 6 0#64 l
  exact put11 m _

theorem op41 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 41)
     :
    Prefix p base stop state t [event base 41]
      (writeAdvanced base 41 t .x12 (0#64 + 1#64)) := by
  rw [← observe_quiet base 41 t (by decide)]
  apply write_prefix b live.stable live.image 41 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 41 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 12) 1 0#64 l
  exact put12 m _

theorem op43 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 43)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 43]
      (writeAdvanced base 43 t .x13 (x + 200#64)) := by
  rw [← observe_quiet base 43 t (by decide)]
  apply write_prefix b live.stable live.image 43 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 43 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 43 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 13) 200 x l
  exact put13 m _

theorem op44 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 44)
     :
    Prefix p base stop state t [event base 44]
      (writeAdvanced base 44 t .x14 (0#64 + 4#64)) := by
  rw [← observe_quiet base 44 t (by decide)]
  apply write_prefix b live.stable live.image 44 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 44 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 14) 4 0#64 l
  exact put14 m _

theorem op45 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 45)
     :
    Prefix p base stop state t [event base 45]
      (writeAdvanced base 45 t .x17 (0#64 + 208#64)) := by
  rw [← observe_quiet base 45 t (by decide)]
  apply write_prefix b live.stable live.image 45 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 45 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 208 0#64 l
  exact put17 m _

theorem op51 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 51)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 51]
      (writeAdvanced base 51 t .x10 (x + 64#64)) := by
  rw [← observe_quiet base 51 t (by decide)]
  apply write_prefix b live.stable live.image 51 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 51 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 51 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 10) 64 x l
  exact put10 m _

theorem op52 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 52)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 52]
      (writeAdvanced base 52 t .x11 (x + 192#64)) := by
  rw [← observe_quiet base 52 t (by decide)]
  apply write_prefix b live.stable live.image 52 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 52 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 52 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 192 x l
  exact put11 m _

theorem op53 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 53)
    {x : Address} (left : t.regs.get? .x21 = some x)  :
    Prefix p base stop state t [event base 53]
      (writeAdvanced base 53 t .x12 (x + 24#64)) := by
  rw [← observe_quiet base 53 t (by decide)]
  apply write_prefix b live.stable live.image 53 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 53 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 53 t writes
  have l := reg21 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 21) (.Regidx 12) 24 x l
  exact put12 m _

theorem op56 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 56)
     :
    Prefix p base stop state t [event base 56]
      (writeAdvanced base 56 t .x6 (0#64 + 56#64)) := by
  rw [← observe_quiet base 56 t (by decide)]
  apply write_prefix b live.stable live.image 56 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 56 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 6) 56 0#64 l
  exact put6 m _

theorem op58 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 58)
     :
    Prefix p base stop state t [event base 58]
      (writeAdvanced base 58 t .x7 (0#64 + 1#64)) := by
  rw [← observe_quiet base 58 t (by decide)]
  apply write_prefix b live.stable live.image 58 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 58 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 7) 1 0#64 l
  exact put7 m _

theorem op62 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 62)
    {x : Address} (left : t.regs.get? .x7 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 62]
      (writeAdvanced base 62 t .x7 (x + y)) := by
  rw [← observe_quiet base 62 t (by decide)]
  apply write_prefix b live.stable live.image 62 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 62 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 62 t writes
  have l := reg7 m _ (prep_read left regs (by decide))
  have r := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 7) (.Regidx 6) (.Regidx 7) x y _ l r (put7 m _)

theorem op64 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 64)
     :
    Prefix p base stop state t [event base 64]
      (writeAdvanced base 64 t .x10 (0#64 + 0#64)) := by
  rw [← observe_quiet base 64 t (by decide)]
  apply write_prefix b live.stable live.image 64 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 64 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 0 0#64 l
  exact put10 m _

theorem op72 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 72)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 72]
      (writeAdvanced base 72 t .x2 (x + 208#64)) := by
  rw [← observe_quiet base 72 t (by decide)]
  apply write_prefix b live.stable live.image 72 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 72 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 72 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 208 x l
  exact put2 m _

end Libp2p.ShellAcceptPending.RISCV64
