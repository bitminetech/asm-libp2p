import Proofs.IdLessRISCV64Support
import Proofs.ConnPendingRISCV64Observations
import Proofs.ConnPendingRISCV64Scalar

namespace Libp2p.ConnPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Sail.ConcurrencyInterfaceV1.PreSail
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (16 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 16 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (16 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (16 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem op11 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 11)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x17 = some y) :
    Prefix p base stop state query out q t [event base 11]
      (writeAdvanced base 11 t .x6 (x * y)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg17 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 14) (.Regidx 17) (.Regidx 6) x y _ l h (put6 m _)

theorem op12 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 12)
    {x y : Address} (left : t.regs.get? .x6 = some x)
    (right : t.regs.get? .x13 = some y) :
    Prefix p base stop state query out q t [event base 12]
      (writeAdvanced base 12 t .x6 (x + y)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg6 m _ (prep_read left regs (by decide))
  have h := reg13 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 6) (.Regidx 13) (.Regidx 6) x y _ l h (put6 m _)

theorem op13 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 13)
    {x y : Address} (left : t.regs.get? .x10 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 13]
      (writeAdvanced base 13 t .x7 (x + y)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 10) (.Regidx 6) (.Regidx 7) x y _ l h (put7 m _)

theorem op15 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 15)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 15]
      (writeAdvanced base 15 t .x29 (x &&& 294#64)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x29 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_andi m _ (.Regidx 28) (.Regidx 29) 294 x l (put29 m _)

theorem op17 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 17)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 17]
      (writeAdvanced base 17 t .x29 (x &&& 24#64)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x29 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_andi m _ (.Regidx 28) (.Regidx 29) 24 x l (put29 m _)

theorem op20 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 20)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 20]
      (writeAdvanced base 20 t .x29 (x >>> (16 : Nat))) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x29 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 20 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact execute_srli m _ (.Regidx 28) (.Regidx 29) x l (put29 m _)

theorem op25 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 25)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 25]
      (writeAdvanced base 25 t .x29 (x &&& 2#64)) := by
  rw [← observe_quiet base 25 t (by decide)]
  apply write_prefix b live.stable live.image 25 live.pc .x29 _ (by decide)
  intro writes _
  let m := prepared base 25 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 25 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_andi m _ (.Regidx 28) (.Regidx 29) 2 x l (put29 m _)

end Libp2p.ConnPending.RISCV64
