import Proofs.ShellClockRISCV64Observations
import Proofs.ShellClockRISCV64Scalar

namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem div1000 (m t : Machine) (left right dest : regidx) (x : Address)
    (l : (rX_bits left).run m = .ok x m)
    (r : (rX_bits right).run m = .ok 1000#64 m)
    (h : (wX_bits dest (x / 1000#64)).run m = .ok () t) :
    (execute_DIV right left dest true).run m = .ok (.Retire_Success ()) t := by
  have raw (a : Address) :
      to_bits_truncate (l:=64) (Int.tdiv (Sail.BitVec.toNatInt a) (Sail.BitVec.toNatInt (1000#64))) =
      a / 1000#64 := by
    change (BitVec.ofInt 65 (↑(a.toNat / 1000))).extractLsb' 0 64 = _
    apply BitVec.eq_of_toNat_eq
    have small := Nat.lt_of_le_of_lt (Nat.div_le_self a.toNat 1000) a.isLt
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofInt,BitVec.toNat_udiv]
    change _ = a.toNat / 1000
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact Nat.mod_eq_of_lt small
  simp only [execute_DIV,run_bind,l,r,if_true,show LeanRV64D.Functions.not true = false by rfl,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,if_false,show (Sail.BitVec.toNatInt (1000#64) == 0) = false by decide,
    raw,h,RETIRE_SUCCESS]
  rfl

theorem op0 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 0)
    {x : Address} (left : t.regs.get? .x10 = some x)
     :
    Prefix p base stop state t [event base 0]
      (writeAdvanced base 0 t .x16 (x + 0#64)) := by
  rw [← observe_quiet base 0 t (by decide)]
  apply write_prefix b live.stable live.image 0 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 0 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 0 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 10) (.Regidx 16) 0 x l
  exact put16 m _

theorem op2 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 2)
    {x : Address} (left : t.regs.get? .x16 = some x)
     :
    Prefix p base stop state t [event base 2]
      (writeAdvanced base 2 t .x11 (x + 8#64)) := by
  rw [← observe_quiet base 2 t (by decide)]
  apply write_prefix b live.stable live.image 2 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 2 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 2 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 11) 8 x l
  exact put11 m _

theorem op9 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 9)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state t [event base 9]
      (writeAdvanced base 9 t .x13 (x * y)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have r := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 13) (.Regidx 15) (.Regidx 13) x y _ l r (put13 m _)

theorem op10 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 10)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state t [event base 10]
      (writeAdvanced base 10 t .x13 (x * y)) := by
  rw [← observe_quiet base 10 t (by decide)]
  apply write_prefix b live.stable live.image 10 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 10 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 10 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have r := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 13) (.Regidx 15) (.Regidx 13) x y _ l r (put13 m _)

theorem op11 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 11)
    {x : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x15 = some 1000#64) :
    Prefix p base stop state t [event base 11]
      (writeAdvanced base 11 t .x14 (x / 1000#64)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have r := reg15 m _ (prep_read right regs (by decide))
  exact div1000 m _ (.Regidx 14) (.Regidx 15) (.Regidx 14) x l r (put14 m _)

theorem op12 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 12)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state t [event base 12]
      (writeAdvanced base 12 t .x13 (x + y)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have r := reg14 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 14) (.Regidx 13) x y _ l r (put13 m _)

theorem op14 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 14)
    {x : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x15 = some 1000#64) :
    Prefix p base stop state t [event base 14]
      (writeAdvanced base 14 t .x13 (x / 1000#64)) := by
  rw [← observe_quiet base 14 t (by decide)]
  apply write_prefix b live.stable live.image 14 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 14 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 14 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have r := reg15 m _ (prep_read right regs (by decide))
  exact div1000 m _ (.Regidx 13) (.Regidx 15) (.Regidx 13) x l r (put13 m _)

theorem op17 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 17)
    {x : Address} (left : t.regs.get? .x16 = some x)
     :
    Prefix p base stop state t [event base 17]
      (writeAdvanced base 17 t .x11 (x + 8#64)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 11) 8 x l
  exact put11 m _

theorem op23 {p : Placement} {s t : Machine} {base state stop : Address}
    (b : Boundary p s base state stop) (live : Live p s base t 23)
    {x : Address} (left : t.regs.get? .x16 = some x)
     :
    Prefix p base stop state t [event base 23]
      (writeAdvanced base 23 t .x10 (x + 8#64)) := by
  rw [← observe_quiet base 23 t (by decide)]
  apply write_prefix b live.stable live.image 23 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 23 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 23 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 10) 8 x l
  exact put10 m _

end Libp2p.ShellClock.RISCV64
