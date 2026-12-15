import Proofs.IdLessRISCV64Support
import Proofs.PromiseKeepRISCV64Observations
import Proofs.PromiseKeepRISCV64Scalar

namespace Libp2p.PromiseKeep.RISCV64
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

private theorem execute_xor (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ^^^ y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .XOR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

private theorem execute_or (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ||| y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .OR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem op11 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 11)
    {x y : Address} (left : t.regs.get? .x10 = some x)
    (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query q t [event base 11]
      (writeAdvanced base 11 t .x17 (x + y)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  have h := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 10) (.Regidx 15) (.Regidx 17) x y _ l h (put17 m _)

theorem op12 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 12)
    {x y : Address} (left : t.regs.get? .x11 = some x)
    (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query q t [event base 12]
      (writeAdvanced base 12 t .x5 (x + y)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have h := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 15) (.Regidx 5) x y _ l h (put5 m _)

theorem op15 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 15)
    {x y : Address} (left : t.regs.get? .x17 = some x)
    (right : t.regs.get? .x5 = some y) :
    Prefix p base stop state query q t [event base 15]
      (writeAdvanced base 15 t .x17 (x ^^^ y)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  have h := reg5 m _ (prep_read right regs (by decide))
  exact execute_xor m _ (.Regidx 5) (.Regidx 17) (.Regidx 17) x y l h (put17 m _)

theorem op16 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 16)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x17 = some y) :
    Prefix p base stop state query q t [event base 16]
      (writeAdvanced base 16 t .x16 (x ||| y)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 16 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg17 m _ (prep_read right regs (by decide))
  exact execute_or m _ (.Regidx 17) (.Regidx 16) (.Regidx 16) x y l h (put16 m _)

theorem op21 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 21)
    {x : Address} (left : t.regs.get? .x11 = some x) :
    Prefix p base stop state query q t [event base 21]
      (writeAdvanced base 21 t .x11 (x + 56#64)) := by
  rw [← observe_quiet base 21 t (by decide)]
  apply write_prefix b live.stable live.image 21 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 21 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 21 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 11) 56 x l
  exact put11 m _

theorem op22 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 22)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query q t [event base 22]
      (writeAdvanced base 22 t .x13 (x + (-1#64))) := by
  rw [← observe_quiet base 22 t (by decide)]
  apply write_prefix b live.stable live.image 22 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 22 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 22 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 13) (-1) x l
  exact put13 m _

theorem op17 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 17)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query q t [event base 17]
      (writeAdvanced base 17 t .x15 (x + 1#64)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 15) (.Regidx 15) 1 x l
  exact put15 m _

theorem load13 {p : Placement} {s t : Machine} {base state query stop address : Address}
    {q : Request} (entry : Boundary p s base state query stop q) (live : Live p s base t 13)
    (ptr : t.regs.get? .x17 = some address)
    (loan : Borrowed q state query (address + 8#64) 1) :
    Prefix p base stop state query q t [event base 13 (some (address + 8#64,1))]
      (writeAdvanced base 13 t .x17 ((mappedBytes (p.view t) (address + 8#64) 1).setWidth 64)) := by
  have obs := observe13 base _ _ ptr
  rw [← show event base 13 (some (address + 8,1)) = event base 13 (some (address + 8#64,1)) from rfl, ← obs]
  apply write_prefix entry live.stable live.image 13 live.pc .x17 _ (by decide)
  intro writes safe
  let m := prepared base 13 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready (address + 8#64) 1 loan).ordinary
  have src := reg17 m _ (prep_read ptr (prepared_regs_peers base 13 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (show address + 8#64 = address + 8#64 from rfl)
    (entry.readUnmasked m ready (address + 8#64) 1 loan) mapped
  change (vmem_read (.Regidx 17) 8 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) (address + 8#64) 1)) m at access
  rw [mappedBytes_peers p t (address + 8#64) 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 8 (.Regidx 17) (.Regidx 17) _ _ (put17 m _) access

theorem load14 {p : Placement} {s t : Machine} {base state query stop address : Address}
    {q : Request} (entry : Boundary p s base state query stop q) (live : Live p s base t 14)
    (ptr : t.regs.get? .x5 = some address)
    (loan : Borrowed q state query (address + 24#64) 1) :
    Prefix p base stop state query q t [event base 14 (some (address + 24#64,1))]
      (writeAdvanced base 14 t .x5 ((mappedBytes (p.view t) (address + 24#64) 1).setWidth 64)) := by
  have obs := observe14 base _ _ ptr
  rw [← show event base 14 (some (address + 24,1)) = event base 14 (some (address + 24#64,1)) from rfl, ← obs]
  apply write_prefix entry live.stable live.image 14 live.pc .x5 _ (by decide)
  intro writes safe
  let m := prepared base 14 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready (address + 24#64) 1 loan).ordinary
  have src := reg5 m _ (prep_read ptr (prepared_regs_peers base 14 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (show address + 24#64 = address + 24#64 from rfl)
    (entry.readUnmasked m ready (address + 24#64) 1 loan) mapped
  change (vmem_read (.Regidx 5) 24 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) (address + 24#64) 1)) m at access
  rw [mappedBytes_peers p t (address + 24#64) 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 24 (.Regidx 5) (.Regidx 5) _ _ (put5 m _) access

end Libp2p.PromiseKeep.RISCV64
