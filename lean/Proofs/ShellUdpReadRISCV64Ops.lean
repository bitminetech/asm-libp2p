import Proofs.ShellRoomRISCV64Steps
import Proofs.ShellUdpReadRISCV64Observations
import Proofs.ShellUdpReadRISCV64Scalar

namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 9200
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

theorem execute_slli3 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (3 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 3 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (3 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (3 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem execute_slli11 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (11 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 11 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (11 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (11 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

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

theorem op11 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 11)
    {x : Address} (left : t.regs.get? .x9 = some x)  :
    Prefix p base stop state t [event base 11]
      (writeAdvanced base 11 t .x5 (x + 104#64)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg9 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 9) (.Regidx 5) 104 x l
  exact put5 m _

theorem op12 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 12)
    {x : Address} (left : t.regs.get? .x19 = some x)  :
    Prefix p base stop state t [event base 12]
      (writeAdvanced base 12 t .x6 (x <<< (3 : Nat))) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg19 m _ (prep_read left regs (by decide))
  exact execute_slli3 m _ (.Regidx 19) (.Regidx 6) x l (put6 m _)

theorem op13 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 13)
    {x : Address} (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 13]
      (writeAdvanced base 13 t .x5 (x + y)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  have r := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 5) (.Regidx 6) (.Regidx 5) x y _ l r (put5 m _)

theorem op18 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 18)
    {x : Address} (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 18]
      (writeAdvanced base 18 t .x5 (x - y)) := by
  rw [← observe_quiet base 18 t (by decide)]
  apply write_prefix b live.stable live.image 18 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 18 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 18 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  have r := reg6 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 5) (.Regidx 6) (.Regidx 5) x y l r (put5 m _)

theorem op19 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 19)
    {x : Address} (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    Prefix p base stop state t [event base 19]
      (writeAdvanced base 19 t .x5 (x - y)) := by
  rw [← observe_quiet base 19 t (by decide)]
  apply write_prefix b live.stable live.image 19 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 19 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 19 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  have r := reg7 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 5) (.Regidx 7) (.Regidx 5) x y l r (put5 m _)

theorem op20 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 20)
     :
    Prefix p base stop state t [event base 20]
      (writeAdvanced base 20 t .x28 (4096#64)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  exact ShellSize.RISCV64.execute_lui m (.Regidx 28) 1 _ (put28 m _)

theorem op21 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 21)
    {x : Address} (left : t.regs.get? .x28 = some x)  :
    Prefix p base stop state t [event base 21]
      (writeAdvanced base 21 t .x28 (x + 18446744073709549632#64)) := by
  rw [← observe_quiet base 21 t (by decide)]
  apply write_prefix b live.stable live.image 21 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 21 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 21 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 28) (.Regidx 28) 2112 x l
  exact put28 m _

theorem op23 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 23)
    {x : Address} (left : t.regs.get? .x18 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 23]
      (writeAdvanced base 23 t .x21 (x + y)) := by
  rw [← observe_quiet base 23 t (by decide)]
  apply write_prefix b live.stable live.image 23 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 23 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 23 t writes
  have l := reg18 m _ (prep_read left regs (by decide))
  have r := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 18) (.Regidx 6) (.Regidx 21) x y _ l r (put21 m _)

theorem op24 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 24)
    {x : Address} (left : t.regs.get? .x21 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    Prefix p base stop state t [event base 24]
      (writeAdvanced base 24 t .x21 (x + y)) := by
  rw [← observe_quiet base 24 t (by decide)]
  apply write_prefix b live.stable live.image 24 live.pc .x21 _ (by decide)
  intro writes _
  let m := prepared base 24 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 24 t writes
  have l := reg21 m _ (prep_read left regs (by decide))
  have r := reg7 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 21) (.Regidx 7) (.Regidx 21) x y _ l r (put21 m _)

theorem op25 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 25)
     :
    Prefix p base stop state t [event base 25]
      (writeAdvanced base 25 t .x5 (0#64 + 128#64)) := by
  rw [← observe_quiet base 25 t (by decide)]
  apply write_prefix b live.stable live.image 25 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 25 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 128 0#64 l
  exact put5 m _

theorem op27 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 27)
    {x : Address} (left : t.regs.get? .x20 = some x)  :
    Prefix p base stop state t [event base 27]
      (writeAdvanced base 27 t .x10 (x + 0#64)) := by
  rw [← observe_quiet base 27 t (by decide)]
  apply write_prefix b live.stable live.image 27 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 27 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 27 t writes
  have l := reg20 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 20) (.Regidx 10) 0 x l
  exact put10 m _

theorem op28 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 28)
    {x : Address} (left : t.regs.get? .x21 = some x)  :
    Prefix p base stop state t [event base 28]
      (writeAdvanced base 28 t .x11 (x + 64#64)) := by
  rw [← observe_quiet base 28 t (by decide)]
  apply write_prefix b live.stable live.image 28 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 28 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 28 t writes
  have l := reg21 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 21) (.Regidx 11) 64 x l
  exact put11 m _

theorem op29 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 29)
     :
    Prefix p base stop state t [event base 29]
      (writeAdvanced base 29 t .x12 (0#64 + 1#64)) := by
  rw [← observe_quiet base 29 t (by decide)]
  apply write_prefix b live.stable live.image 29 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 29 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 12) 1 0#64 l
  exact put12 m _

theorem op30 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 30)
    {x : Address} (left : t.regs.get? .x12 = some x)  :
    Prefix p base stop state t [event base 30]
      (writeAdvanced base 30 t .x12 (x <<< (11 : Nat))) := by
  rw [← observe_quiet base 30 t (by decide)]
  apply write_prefix b live.stable live.image 30 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 30 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 30 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  exact execute_slli11 m _ (.Regidx 12) (.Regidx 12) x l (put12 m _)

theorem op31 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 31)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 31]
      (writeAdvanced base 31 t .x14 (x + 64#64)) := by
  rw [← observe_quiet base 31 t (by decide)]
  apply write_prefix b live.stable live.image 31 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 31 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 31 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 14) 64 x l
  exact put14 m _

theorem op32 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 32)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 32]
      (writeAdvanced base 32 t .x15 (x + 192#64)) := by
  rw [← observe_quiet base 32 t (by decide)]
  apply write_prefix b live.stable live.image 32 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 32 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 32 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 15) 192 x l
  exact put15 m _

theorem op33 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 33)
     :
    Prefix p base stop state t [event base 33]
      (writeAdvanced base 33 t .x13 (0#64 + 64#64)) := by
  rw [← observe_quiet base 33 t (by decide)]
  apply write_prefix b live.stable live.image 33 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 33 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 13) 64 0#64 l
  exact put13 m _

theorem op34 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 34)
     :
    Prefix p base stop state t [event base 34]
      (writeAdvanced base 34 t .x17 (0#64 + 207#64)) := by
  rw [← observe_quiet base 34 t (by decide)]
  apply write_prefix b live.stable live.image 34 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 34 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 207 0#64 l
  exact put17 m _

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

theorem op37 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 37)
    {x : Address} (left : t.regs.get? .x5 = some x)  :
    Prefix p base stop state t [event base 37]
      (writeAdvanced base 37 t .x5 (x <<< (11 : Nat))) := by
  rw [← observe_quiet base 37 t (by decide)]
  apply write_prefix b live.stable live.image 37 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 37 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 37 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  exact execute_slli11 m _ (.Regidx 5) (.Regidx 5) x l (put5 m _)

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
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 40]
      (writeAdvanced base 40 t .x10 (x + 64#64)) := by
  rw [← observe_quiet base 40 t (by decide)]
  apply write_prefix b live.stable live.image 40 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 40 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 40 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 10) 64 x l
  exact put10 m _

theorem op41 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 41)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 41]
      (writeAdvanced base 41 t .x11 (x + 192#64)) := by
  rw [← observe_quiet base 41 t (by decide)]
  apply write_prefix b live.stable live.image 41 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 41 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 41 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 192 x l
  exact put11 m _

theorem op42 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 42)
    {x : Address} (left : t.regs.get? .x21 = some x)  :
    Prefix p base stop state t [event base 42]
      (writeAdvanced base 42 t .x12 (x + 24#64)) := by
  rw [← observe_quiet base 42 t (by decide)]
  apply write_prefix b live.stable live.image 42 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 42 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 42 t writes
  have l := reg21 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 21) (.Regidx 12) 24 x l
  exact put12 m _

theorem op45 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 45)
    {x : Address} (left : t.regs.get? .x22 = some x)  :
    Prefix p base stop state t [event base 45]
      (writeAdvanced base 45 t .x6 (x + 71#64)) := by
  rw [← observe_quiet base 45 t (by decide)]
  apply write_prefix b live.stable live.image 45 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 45 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 45 t writes
  have l := reg22 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 22) (.Regidx 6) 71 x l
  exact put6 m _

theorem op46 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 46)
    {x : Address} (left : t.regs.get? .x6 = some x)  :
    Prefix p base stop state t [event base 46]
      (writeAdvanced base 46 t .x6 (x &&& 0xfffffffffffffff8#64)) := by
  rw [← observe_quiet base 46 t (by decide)]
  apply write_prefix b live.stable live.image 46 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 46 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 46 t writes
  have l := reg6 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_andi m _ (.Regidx 6) (.Regidx 6) 4088 x l (put6 m _)

theorem op48 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 48)
     :
    Prefix p base stop state t [event base 48]
      (writeAdvanced base 48 t .x7 (0#64 + 24#64)) := by
  rw [← observe_quiet base 48 t (by decide)]
  apply write_prefix b live.stable live.image 48 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 48 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 7) 24 0#64 l
  exact put7 m _

theorem op53 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 53)
    {x : Address} (left : t.regs.get? .x7 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state t [event base 53]
      (writeAdvanced base 53 t .x7 (x + y)) := by
  rw [← observe_quiet base 53 t (by decide)]
  apply write_prefix b live.stable live.image 53 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 53 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 53 t writes
  have l := reg7 m _ (prep_read left regs (by decide))
  have r := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 7) (.Regidx 6) (.Regidx 7) x y _ l r (put7 m _)

theorem op56 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 56)
     :
    Prefix p base stop state t [event base 56]
      (writeAdvanced base 56 t .x10 (0#64 + 0#64)) := by
  rw [← observe_quiet base 56 t (by decide)]
  apply write_prefix b live.stable live.image 56 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 56 (applyPeerWrites t writes)
  have l := read_x0 m
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 0 0#64 l
  exact put10 m _

theorem op64 {p : Placement} {s t : Machine} {base stop : Address} {state : Args}
    (b : Boundary p s base state stop) (live : Live p s base t 64)
    {x : Address} (left : t.regs.get? .x2 = some x)  :
    Prefix p base stop state t [event base 64]
      (writeAdvanced base 64 t .x2 (x + 208#64)) := by
  rw [← observe_quiet base 64 t (by decide)]
  apply write_prefix b live.stable live.image 64 live.pc .x2 _ (by decide)
  intro writes _
  let m := prepared base 64 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 64 t writes
  have l := reg2 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 208 x l
  exact put2 m _

end Libp2p.ShellUdpRead.RISCV64
