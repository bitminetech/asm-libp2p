import Proofs.ShellRoomRISCV64Steps
import Proofs.ShellFlushRISCV64Observations
import Proofs.ShellFlushRISCV64Scalar

namespace Libp2p.ShellFlush.RISCV64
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
      (writeAdvanced base 0 t .x2 (x + 18446744073709551456#64)) := by
  rw [← observe_quiet base 0 t (by decide)]
  apply write_prefix b live.stable live.image 0 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 0 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 0 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 3936 x l
  exact put2 m _

theorem op7 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 7)
    {x : Address} (left : t.regs.get? .x10 = some x)  :
    Prefix p base stop state t [event base 7]
      (writeAdvanced base 7 t .x9 (x + 0#64)) := by
  rw [← observe_quiet base 7 t (by decide)]
  apply write_prefix b live.stable live.image 7 live.pc .x9 _ (by decide)
  intro writes _
  let m := prepared base 7 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 7 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 9) 0 x l
  exact put9 m _

theorem op8 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 8)
    {x : Address} (left : t.regs.get? .x11 = some x)  :
    Prefix p base stop state t [event base 8]
      (writeAdvanced base 8 t .x18 (x + 0#64)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x18 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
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
      (writeAdvanced base 16 t .x10 (0#64 + 1#64)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 1 0#64 l
  exact put10 m _

theorem op17 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 17)
     :
    Prefix p base stop state t [event base 17]
      (writeAdvanced base 17 t .x6 (0#64 + 64#64)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 6) 64 0#64 l
  exact put6 m _

theorem op19 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 19)
     :
    Prefix p base stop state t [event base 19]
      (writeAdvanced base 19 t .x19 (0#64 + 0#64)) := by
  rw [← observe_quiet base 19 t (by decide)]
  apply write_prefix b live.stable live.image 19 live.pc .x19 _ (by decide)
  intro writes _
  let m := prepared base 19 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 19) 0 0#64 l
  exact put19 m _

theorem op20 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 20)
     :
    Prefix p base stop state t [event base 20]
      (writeAdvanced base 20 t .x21 (0#64 + 0#64)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 21) 0 0#64 l
  exact put21 m _

theorem op22 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 22)
    {x : Address} (left : t.regs.get? .x9 = some x)  :
    Prefix p base stop state t [event base 22]
      (writeAdvanced base 22 t .x11 (x + 32#64)) := by
  rw [← observe_quiet base 22 t (by decide)]
  apply write_prefix b live.stable live.image 22 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 22 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 22 t writes
  have l := reg9 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 9) (.Regidx 11) 32 x l
  exact put11 m _

theorem op23 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 23)
    {x : Address} (left : t.regs.get? .x11 = some x) {y : Address} (right : t.regs.get? .x19 = some y) :
    Prefix p base stop state t [event base 23]
      (writeAdvanced base 23 t .x11 (x + y)) := by
  rw [← observe_quiet base 23 t (by decide)]
  apply write_prefix b live.stable live.image 23 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 23 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 23 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have r := reg19 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 19) (.Regidx 11) x y _ l r (put11 m _)

theorem op24 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 24)
    {x : Address} (left : t.regs.get? .x20 = some x) {y : Address} (right : t.regs.get? .x19 = some y) :
    Prefix p base stop state t [event base 24]
      (writeAdvanced base 24 t .x12 (x - y)) := by
  rw [← observe_quiet base 24 t (by decide)]
  apply write_prefix b live.stable live.image 24 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 24 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 24 t writes
  have l := reg20 m _ (prep_read left regs (by decide))
  have r := reg19 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 20) (.Regidx 19) (.Regidx 12) x y l r (put12 m _)

theorem op25 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 25)
     :
    Prefix p base stop state t [event base 25]
      (writeAdvanced base 25 t .x13 (16384#64)) := by
  rw [← observe_quiet base 25 t (by decide)]
  apply write_prefix b live.stable live.image 25 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 25 (applyPeerWrites t writes)
  exact ShellSize.RISCV64.execute_lui m (.Regidx 13) 4 _ (put13 m _)

theorem op26 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 26)
    {x : Address} (left : t.regs.get? .x13 = some x)  :
    Prefix p base stop state t [event base 26]
      (writeAdvanced base 26 t .x13 (x + 64#64)) := by
  rw [← observe_quiet base 26 t (by decide)]
  apply write_prefix b live.stable live.image 26 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 26 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 26 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 13) 64 x l
  exact put13 m _

theorem op27 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 27)
     :
    Prefix p base stop state t [event base 27]
      (writeAdvanced base 27 t .x14 (0#64 + 0#64)) := by
  rw [← observe_quiet base 27 t (by decide)]
  apply write_prefix b live.stable live.image 27 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 27 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 14) 0 0#64 l
  exact put14 m _

theorem op28 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 28)
     :
    Prefix p base stop state t [event base 28]
      (writeAdvanced base 28 t .x15 (0#64 + 0#64)) := by
  rw [← observe_quiet base 28 t (by decide)]
  apply write_prefix b live.stable live.image 28 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 28 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 15) 0 0#64 l
  exact put15 m _

theorem op29 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 29)
     :
    Prefix p base stop state t [event base 29]
      (writeAdvanced base 29 t .x17 (0#64 + 206#64)) := by
  rw [← observe_quiet base 29 t (by decide)]
  apply write_prefix b live.stable live.image 29 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 29 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 206 0#64 l
  exact put17 m _

theorem op31 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 31)
     :
    Prefix p base stop state t [event base 31]
      (writeAdvanced base 31 t .x31 (0#64 + 18446744073709551605#64)) := by
  rw [← observe_quiet base 31 t (by decide)]
  apply write_prefix b live.stable live.image 31 live.pc .x31 _ (by decide)
  intro writes _
  let m := prepared base 31 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 31) 4085 0#64 l
  exact put31 m _

theorem op35 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 35)
    {x : Address} (left : t.regs.get? .x19 = some x) {y : Address} (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 35]
      (writeAdvanced base 35 t .x19 (x + y)) := by
  rw [← observe_quiet base 35 t (by decide)]
  apply write_prefix b live.stable live.image 35 live.pc .x19 _ (by decide)
  intro writes _
  let m := prepared base 35 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 35 t writes
  have l := reg19 m _ (prep_read left regs (by decide))
  have r := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 19) (.Regidx 10) (.Regidx 19) x y _ l r (put19 m _)

theorem op38 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 38)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 38]
      (writeAdvanced base 38 t .x10 (x + 112#64)) := by
  rw [← observe_quiet base 38 t (by decide)]
  apply write_prefix b live.stable live.image 38 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 38 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 38 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 10) 112 x l
  exact put10 m _

theorem op39 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 39)
     :
    Prefix p base stop state t [event base 39]
      (writeAdvanced base 39 t .x5 (0#64 + 1#64)) := by
  rw [← observe_quiet base 39 t (by decide)]
  apply write_prefix b live.stable live.image 39 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 39 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 1 0#64 l
  exact put5 m _

theorem op45 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 45)
    {x : Address} (left : t.regs.get? .x20 = some x) {y : Address} (right : t.regs.get? .x19 = some y) :
    Prefix p base stop state t [event base 45]
      (writeAdvanced base 45 t .x20 (x - y)) := by
  rw [← observe_quiet base 45 t (by decide)]
  apply write_prefix b live.stable live.image 45 live.pc .x20 _ (by decide)
  intro writes _
  let m := prepared base 45 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 45 t writes
  have l := reg20 m _ (prep_read left regs (by decide))
  have r := reg19 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 20) (.Regidx 19) (.Regidx 20) x y l r (put20 m _)

theorem op47 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 47)
    {x : Address} (left : t.regs.get? .x10 = some x)  :
    Prefix p base stop state t [event base 47]
      (writeAdvanced base 47 t .x11 (x + 0#64)) := by
  rw [← observe_quiet base 47 t (by decide)]
  apply write_prefix b live.stable live.image 47 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 47 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 47 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 11) 0 x l
  exact put11 m _

theorem op48 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 48)
    {x : Address} (left : t.regs.get? .x9 = some x)  :
    Prefix p base stop state t [event base 48]
      (writeAdvanced base 48 t .x12 (x + 32#64)) := by
  rw [← observe_quiet base 48 t (by decide)]
  apply write_prefix b live.stable live.image 48 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 48 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 48 t writes
  have l := reg9 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 9) (.Regidx 12) 32 x l
  exact put12 m _

theorem op51 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 51)
    {x : Address} (left : t.regs.get? .x18 = some x)  :
    Prefix p base stop state t [event base 51]
      (writeAdvanced base 51 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 51 t (by decide)]
  apply write_prefix b live.stable live.image 51 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 51 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 51 t writes
  have l := reg18 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 18) (.Regidx 10) 0 x l
  exact put10 m _

theorem op52 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 52)
     :
    Prefix p base stop state t [event base 52]
      (writeAdvanced base 52 t .x11 (0#64 + 5#64)) := by
  rw [← observe_quiet base 52 t (by decide)]
  apply write_prefix b live.stable live.image 52 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 52 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 11) 5 0#64 l
  exact put11 m _

theorem op54 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 54)
    {x : Address} (left : t.regs.get? .x19 = some x)  :
    Prefix p base stop state t [event base 54]
      (writeAdvanced base 54 t .x13 (x + 0#64)) := by
  rw [← observe_quiet base 54 t (by decide)]
  apply write_prefix b live.stable live.image 54 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 54 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 54 t writes
  have l := reg19 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 19) (.Regidx 13) 0 x l
  exact put13 m _

theorem op58 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 58)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 58]
      (writeAdvanced base 58 t .x11 (x + 112#64)) := by
  rw [← observe_quiet base 58 t (by decide)]
  apply write_prefix b live.stable live.image 58 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 58 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 58 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 112 x l
  exact put11 m _

theorem op62 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 62)
    {y : Address} (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state t [event base 62]
      (writeAdvanced base 62 t .x21 (0#64 - y)) := by
  rw [← observe_quiet base 62 t (by decide)]
  apply write_prefix b live.stable live.image 62 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 62 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 62 t writes
  have l := read_x0 m
  have r := reg10 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 0) (.Regidx 10) (.Regidx 21) 0#64 y l r (put21 m _)

theorem op64 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 64)
    {x : Address} (left : t.regs.get? .x9 = some x)  :
    Prefix p base stop state t [event base 64]
      (writeAdvanced base 64 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 64 t (by decide)]
  apply write_prefix b live.stable live.image 64 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 64 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 64 t writes
  have l := reg9 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 9) (.Regidx 10) 0 x l
  exact put10 m _

theorem op65 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 65)
    {x : Address} (left : t.regs.get? .x18 = some x)  :
    Prefix p base stop state t [event base 65]
      (writeAdvanced base 65 t .x11 (x + 0#64)) := by
  rw [← observe_quiet base 65 t (by decide)]
  apply write_prefix b live.stable live.image 65 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 65 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 65 t writes
  have l := reg18 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 18) (.Regidx 11) 0 x l
  exact put11 m _

theorem op66 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 66)
    {x : Address} (left : t.regs.get? .x21 = some x)  :
    Prefix p base stop state t [event base 66]
      (writeAdvanced base 66 t .x12 (x + 0#64)) := by
  rw [← observe_quiet base 66 t (by decide)]
  apply write_prefix b live.stable live.image 66 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 66 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 66 t writes
  have l := reg21 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 21) (.Regidx 12) 0 x l
  exact put12 m _

theorem op68 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 68)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 68]
      (writeAdvanced base 68 t .x12 (x + 112#64)) := by
  rw [← observe_quiet base 68 t (by decide)]
  apply write_prefix b live.stable live.image 68 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 68 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 68 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 12) 112 x l
  exact put12 m _

theorem op70 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 70)
     :
    Prefix p base stop state t [event base 70]
      (writeAdvanced base 70 t .x10 (0#64 + 0#64)) := by
  rw [← observe_quiet base 70 t (by decide)]
  apply write_prefix b live.stable live.image 70 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 70 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 0 0#64 l
  exact put10 m _

theorem op77 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 77)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 77]
      (writeAdvanced base 77 t .x2 (x + 160#64)) := by
  rw [← observe_quiet base 77 t (by decide)]
  apply write_prefix b live.stable live.image 77 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 77 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 77 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 160 x l
  exact put2 m _

end Libp2p.ShellFlush.RISCV64
