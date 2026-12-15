import Proofs.IdLessRISCV64Support
import Proofs.StreamFindProtoRISCV64Observations
import Proofs.StreamFindProtoRISCV64Scalar

namespace Libp2p.StreamFindProto.RISCV64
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

theorem op1 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 1)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query out q t [event base 1]
      (writeAdvanced base 1 t .x13 (x + y)) := by
  rw [← observe_quiet base 1 t (by decide)]
  apply write_prefix b live.stable live.image 1 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 1 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 1 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 10) (.Regidx 13) x y _ l h (put13 m _)

theorem op5 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 5)
    {x y : Address} (left : t.regs.get? .x15 = some x)
    (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query out q t [event base 5]
      (writeAdvanced base 5 t .x15 (x - y)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact execute_sub m _ (.Regidx 16) (.Regidx 15) (.Regidx 15) x y l h (put15 m _)

theorem op6 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 6)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query out q t [event base 6]
      (writeAdvanced base 6 t .x15 (x + (-1#64))) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 15) (.Regidx 15) (-1) x l
  exact put15 m _

theorem op7 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 7)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x11 = some y) :
    Prefix p base stop state query out q t [event base 7]
      (writeAdvanced base 7 t .x16 (x + y)) := by
  rw [← observe_quiet base 7 t (by decide)]
  apply write_prefix b live.stable live.image 7 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 7 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 7 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg11 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 11) (.Regidx 16) x y _ l h (put16 m _)

theorem op8 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 8)
    {x : Address} (left : t.regs.get? .x16 = some x) :
    Prefix p base stop state query out q t [event base 8]
      (writeAdvanced base 8 t .x16 (x + 16#64)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 16) (16) x l
  exact put16 m _

theorem op15 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 15)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 15]
      (writeAdvanced base 15 t .x7 (x + y)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 6) (.Regidx 7) x y _ l h (put7 m _)

theorem op16 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 16)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 16]
      (writeAdvanced base 16 t .x28 (x + y)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 16 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 6) (.Regidx 28) x y _ l h (put28 m _)

theorem op20 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 20)
    {x : Address} (left : t.regs.get? .x6 = some x) :
    Prefix p base stop state query out q t [event base 20]
      (writeAdvanced base 20 t .x6 (x + 1#64)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 20 t writes
  have l := reg6 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 6) (.Regidx 6) (1) x l
  exact put6 m _

theorem op22 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 22)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query out q t [event base 22]
      (writeAdvanced base 22 t .x13 (x + 136#64)) := by
  rw [← observe_quiet base 22 t (by decide)]
  apply write_prefix b live.stable live.image 22 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 22 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 22 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 13) (136) x l
  exact put13 m _

theorem op23 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 23)
    {x : Address} (left : t.regs.get? .x17 = some x) :
    Prefix p base stop state query out q t [event base 23]
      (writeAdvanced base 23 t .x17 (x + 1#64)) := by
  rw [← observe_quiet base 23 t (by decide)]
  apply write_prefix b live.stable live.image 23 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 23 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 23 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 17) (.Regidx 17) (1) x l
  exact put17 m _

theorem load_query {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 17)
    (ptr : t.regs.get? .x7 = some address)
    (loan : Borrowed q state query address 1) :
    Prefix p base stop state query out q t [event base 17 (some (address,1))]
      (writeAdvanced base 17 t .x7 ((mappedBytes (p.view t) address 1).setWidth 64)) := by
  rw [← observe17 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 17 live.pc .x7 _ (by decide)
  intro writes safe
  let m := prepared base 17 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready address 1 loan).ordinary
  have src := reg7 m _ (prep_read ptr (prepared_regs_peers base 17 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero address)
    (entry.readUnmasked m ready address 1 loan) mapped
  change (vmem_read (.Regidx 7) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) address 1)) m at access
  rw [mappedBytes_peers p t address 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 0 (.Regidx 7) (.Regidx 7) _ _ (put7 m _) access

theorem load_record {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 18)
    (ptr : t.regs.get? .x28 = some address)
    (loan : Borrowed q state query (address + 8#64) 1) :
    Prefix p base stop state query out q t [event base 18 (some (address + 8#64,1))]
      (writeAdvanced base 18 t .x28 ((mappedBytes (p.view t) (address + 8#64) 1).setWidth 64)) := by
  rw [← observe18 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 18 live.pc .x28 _ (by decide)
  intro writes safe
  let m := prepared base 18 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready (address + 8#64) 1 loan).ordinary
  have src := reg28 m _ (prep_read ptr (prepared_regs_peers base 18 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (show address + 8#64 = address + 8#64 from rfl)
    (entry.readUnmasked m ready (address + 8#64) 1 loan) mapped
  change (vmem_read (.Regidx 28) 8 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) (address + 8#64) 1)) m at access
  rw [mappedBytes_peers p t (address + 8#64) 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 8 (.Regidx 28) (.Regidx 28) _ _ (put28 m _) access

end Libp2p.StreamFindProto.RISCV64
