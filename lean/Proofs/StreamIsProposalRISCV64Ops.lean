import Proofs.IdLessRISCV64Support
import Proofs.StreamIsProposalRISCV64Observations
import Proofs.StreamIsProposalRISCV64Scalar

namespace Libp2p.StreamIsProposal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem execute_sub (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

theorem op3 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 3)
    {x y : Address} (left : t.regs.get? .x15 = some x)
    (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query out q t [event base 3]
      (writeAdvanced base 3 t .x15 (x - y)) := by
  rw [← observe_quiet base 3 t (by decide)]
  apply write_prefix b live.stable live.image 3 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 3 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 3 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact execute_sub m _ (.Regidx 16) (.Regidx 15) (.Regidx 15) x y l h (put15 m _)

theorem op4 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 4)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query out q t [event base 4]
      (writeAdvanced base 4 t .x15 (x + (-1#64))) := by
  rw [← observe_quiet base 4 t (by decide)]
  apply write_prefix b live.stable live.image 4 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 4 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 4 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 15) (.Regidx 15) (-1) x l
  exact put15 m _

theorem op5 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 5)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x11 = some y) :
    Prefix p base stop state query out q t [event base 5]
      (writeAdvanced base 5 t .x16 (x + y)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg11 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 11) (.Regidx 16) x y _ l h (put16 m _)

theorem op6 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 6)
    {x : Address} (left : t.regs.get? .x16 = some x) :
    Prefix p base stop state query out q t [event base 6]
      (writeAdvanced base 6 t .x16 (x + 16#64)) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 16) (16) x l
  exact put16 m _

theorem op12 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 12)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 12]
      (writeAdvanced base 12 t .x7 (x + y)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 6) (.Regidx 7) x y _ l h (put7 m _)

theorem op13 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 13)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 13]
      (writeAdvanced base 13 t .x28 (x + y)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 6) (.Regidx 28) x y _ l h (put28 m _)

theorem op17 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 17)
    {x : Address} (left : t.regs.get? .x6 = some x) :
    Prefix p base stop state query out q t [event base 17]
      (writeAdvanced base 17 t .x6 (x + 1#64)) := by
  rw [← observe_quiet base 17 t (by decide)]
  apply write_prefix b live.stable live.image 17 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 17 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 17 t writes
  have l := reg6 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 6) (.Regidx 6) (1) x l
  exact put6 m _

theorem load_query {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 14)
    (ptr : t.regs.get? .x7 = some address)
    (loan : Borrowed q state query address 1) :
    Prefix p base stop state query out q t [event base 14 (some (address,1))]
      (writeAdvanced base 14 t .x7 ((mappedBytes (p.view t) address 1).setWidth 64)) := by
  rw [← observe14 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 14 live.pc .x7 _ (by decide)
  intro writes safe
  let m := prepared base 14 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready address 1 loan).ordinary
  have src := reg7 m _ (prep_read ptr (prepared_regs_peers base 14 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero address)
    (entry.readUnmasked m ready address 1 loan) mapped
  change (vmem_read (.Regidx 7) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) address 1)) m at access
  rw [mappedBytes_peers p t address 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 0 (.Regidx 7) (.Regidx 7) _ _ (put7 m _) access

theorem load_record {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 15)
    (ptr : t.regs.get? .x28 = some address)
    (loan : Borrowed q state query (address + 8#64) 1) :
    Prefix p base stop state query out q t [event base 15 (some (address + 8#64,1))]
      (writeAdvanced base 15 t .x28 ((mappedBytes (p.view t) (address + 8#64) 1).setWidth 64)) := by
  rw [← observe15 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 15 live.pc .x28 _ (by decide)
  intro writes safe
  let m := prepared base 15 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready (address + 8#64) 1 loan).ordinary
  have src := reg28 m _ (prep_read ptr (prepared_regs_peers base 15 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (show address + 8#64 = address + 8#64 from rfl)
    (entry.readUnmasked m ready (address + 8#64) 1 loan) mapped
  change (vmem_read (.Regidx 28) 8 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) (address + 8#64) 1)) m at access
  rw [mappedBytes_peers p t (address + 8#64) 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 8 (.Regidx 28) (.Regidx 28) _ _ (put28 m _) access

end Libp2p.StreamIsProposal.RISCV64
