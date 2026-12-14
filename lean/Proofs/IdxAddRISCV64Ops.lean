import Proofs.IdxAddRISCV64Observations
import Proofs.IdxAddRISCV64Scalar

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op5 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 5)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query output count t [event base 5]
      (writeAdvanced base 5 t .x16 (x >>> (63 : Nat))) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 5 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  exact execute_srli m _ (.Regidx 13) (.Regidx 16) x l (put16 m _)

theorem op6 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 6)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query output count t [event base 6]
      (writeAdvanced base 6 t .x13 (x + x)) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 6 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 13) (.Regidx 13) x x _ l l (put13 m _)

theorem op7 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 7)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query output count t [event base 7]
      (writeAdvanced base 7 t .x14 (x + x)) := by
  rw [← observe_quiet base 7 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 7 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 7 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 7 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 14) (.Regidx 14) (.Regidx 14) x x _ l l (put14 m _)

theorem op8 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 8)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query output count t [event base 8]
      (writeAdvanced base 8 t .x14 (x + y)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 8 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 14) (.Regidx 16) (.Regidx 14) x y _ l h (put14 m _)

theorem op9 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 9)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x11 = some y) :
    Prefix p base stop state query output count t [event base 9]
      (writeAdvanced base 9 t .x16 (borrow x y)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 9 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg11 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sltu m _ (.Regidx 14) (.Regidx 11) (.Regidx 16) x y l h (put16 m _)

theorem op10 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 10)
    {x : Address} (left : t.regs.get? .x16 = some x) :
    Prefix p base stop state query output count t [event base 10]
      (writeAdvanced base 10 t .x16 (x - 1#64)) := by
  rw [← observe_quiet base 10 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 10 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 10 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 10 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 16) (-1) x l
  rw [show sign_extend (m := 64) (-1 : BitVec 12) = -1#64 from by decide +kernel, ← BitVec.sub_eq_add_neg]
  exact put16 m _

theorem op11 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 11)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x11 = some y) :
    Prefix p base stop state query output count t [event base 11]
      (writeAdvanced base 11 t .x16 (x &&& y)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 11 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg11 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_and m _ (.Regidx 16) (.Regidx 11) (.Regidx 16) x y l h (put16 m _)

theorem op12 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 12)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query output count t [event base 12]
      (writeAdvanced base 12 t .x14 (x - y)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 12 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 14) (.Regidx 16) (.Regidx 14) x y l h (put14 m _)

theorem op13 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 13)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query output count t [event base 13]
      (writeAdvanced base 13 t .x15 (x - 1#64)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 13 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 15) (.Regidx 15) (-1) x l
  rw [show sign_extend (m := 64) (-1 : BitVec 12) = -1#64 from by decide +kernel, ← BitVec.sub_eq_add_neg]
  exact put15 m _

theorem op15 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 15)
    {x : Address} (left : t.regs.get? .x12 = some x) :
    Prefix p base stop state query output count t [event base 15]
      (writeAdvanced base 15 t .x12 (x + 1#64)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 15 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 12) (.Regidx 12) 1 x l
  exact put12 m _

theorem op16 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 16)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query output count t [event base 16]
      (writeAdvanced base 16 t .x16 (x <<< (2 : Nat))) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 16 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 16 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  exact execute_slli m _ (.Regidx 14) (.Regidx 16) x l (put16 m _)

theorem op17 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 17)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query output count t [event base 17]
      (writeAdvanced base 17 t .x16 (x + y)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 17 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 10) (.Regidx 16) x y _ l h (put16 m _)

theorem op20 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 20)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query output count t [event base 20]
      (writeAdvanced base 20 t .x14 (x + 1#64)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable (live.image b.image) 20 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 20 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 14) (.Regidx 14) 1 x l
  exact put14 m _


end Libp2p.IdxAdd.RISCV64
