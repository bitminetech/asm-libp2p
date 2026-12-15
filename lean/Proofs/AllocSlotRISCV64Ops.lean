import Proofs.IdLessRISCV64Support
import Proofs.AllocSlotRISCV64Observations
import Proofs.AllocSlotRISCV64Scalar

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem reg5 (t : Machine) (value : Address) (known : t.regs.get? .x5 = some value) :
    (rX_bits (.Regidx 5)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x5 value known]

theorem put5 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 5) value).run t = .ok () (put t .x5 value) := rfl

private theorem execute_or (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ||| y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .OR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem op4 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 4)
    {x y : Address} (left : t.regs.get? .x11 = some x) (right : t.regs.get? .x13 = some y) :
    Prefix p base stop state query out q t [event base 4]
      (writeAdvanced base 4 t .x16 (x + y)) := by
  rw [← observe_quiet base 4 t (by decide)]
  apply write_prefix b live.stable live.image 4 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 4 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 4 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have h := reg13 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 13) (.Regidx 16) x y _ l h (put16 m _)

theorem op8 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 8)
    {x y : Address} (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 8]
      (writeAdvanced base 8 t .x13 (x + y)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 15) (.Regidx 13) x y _ l h (put13 m _)

theorem op14 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 14)
    {x y : Address} (left : t.regs.get? .x17 = some x) (right : t.regs.get? .x5 = some y) :
    Prefix p base stop state query out q t [event base 14]
      (writeAdvanced base 14 t .x17 (x ||| y)) := by
  rw [← observe_quiet base 14 t (by decide)]
  apply write_prefix b live.stable live.image 14 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 14 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 14 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  have h := reg5 m _ (prep_read right regs (by decide))
  exact execute_or m _ (.Regidx 5) (.Regidx 17) (.Regidx 17) x y l h (put17 m _)

theorem op9 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 9)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query out q t [event base 9]
      (writeAdvanced base 9 t .x14 (x + (-1#64))) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 14) (.Regidx 14) (-1) x l
  exact put14 m _

theorem op11 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 11)
    {x : Address} (left : t.regs.get? .x17 = some x) :
    Prefix p base stop state query out q t [event base 11]
      (writeAdvanced base 11 t .x17 (x + 1#64)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 17) (.Regidx 17) (1) x l
  exact put17 m _

theorem op16 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 16)
    {x : Address} (left : t.regs.get? .x16 = some x) :
    Prefix p base stop state query out q t [event base 16]
      (writeAdvanced base 16 t .x16 (x + 8#64)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 16 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 16) (8) x l
  exact put16 m _

theorem op17 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 17)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query out q t [event base 17]
      (writeAdvanced base 17 t .x15 (x + (-8#64))) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 15) (.Regidx 15) (-8) x l
  exact put15 m _

theorem op6 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 6)
    {x : Address} (left : t.regs.get? .x17 = some x) :
    Prefix p base stop state query out q t [event base 6]
      (writeAdvanced base 6 t .x5 (x >>> 32)) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  change (execute_SHIFTIOP 32 (.Regidx 17) (.Regidx 5) .SRLI).run m =
    .ok (.Retire_Success ()) (put m .x5 (x >>> 32))
  simp only [execute_SHIFTIOP, run_bind, l, run_pure]
  rfl

theorem op13 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 13)
    {x : Address} (left : t.regs.get? .x5 = some x) :
    Prefix p base stop state query out q t [event base 13]
      (writeAdvanced base 13 t .x5 (x <<< 32)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  change (execute_SHIFTIOP 32 (.Regidx 5) (.Regidx 5) .SLLI).run m =
    .ok (.Retire_Success ()) (put m .x5 (x <<< 32))
  simp only [execute_SHIFTIOP, run_bind, l, run_pure]
  rfl

end Libp2p.AllocSlot.RISCV64
