import Proofs.IdLessRISCV64Support
import Proofs.MsProtoPutRISCV64Observations
import Proofs.MsProtoPutRISCV64Scalar

namespace Libp2p.MsProtoPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op2 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 2)
    {x y : Address} (left : t.regs.get? .x11 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query out q t [event base 2]
      (writeAdvanced base 2 t .x11 (x + y)) := by
  rw [← observe_quiet base 2 t (by decide)]
  apply write_prefix b live.stable live.image 2 live.pc .x11 _ (by decide)
  intro writes _
  let m := prepared base 2 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 2 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have h := reg14 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 14) (.Regidx 11) x y _ l h (put11 m _)

theorem op3 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 3)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query out q t [event base 3]
      (writeAdvanced base 3 t .x14 (x + 1#64)) := by
  rw [← observe_quiet base 3 t (by decide)]
  apply write_prefix b live.stable live.image 3 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 3 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 3 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 14) 1 x l
  exact put14 m _

theorem op5 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 5)
    {x : Address} (left : t.regs.get? .x12 = some x) :
    Prefix p base stop state query out q t [event base 5]
      (writeAdvanced base 5 t .x15 (x + 9#64)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 12) (.Regidx 15) 9 x l
  exact put15 m _

theorem op10 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 10)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query out q t [event base 10]
      (writeAdvanced base 10 t .x15 (x + 1#64)) := by
  rw [← observe_quiet base 10 t (by decide)]
  apply write_prefix b live.stable live.image 10 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 10 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 10 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 15) (.Regidx 15) 1 x l
  exact put15 m _

theorem op11 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 11)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query out q t [event base 11]
      (writeAdvanced base 11 t .x14 (x + 1#64)) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 14) (.Regidx 14) 1 x l
  exact put14 m _

theorem op12 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 12)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query out q t [event base 12]
      (writeAdvanced base 12 t .x14 (x + 1#64)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 14) (.Regidx 14) 1 x l
  exact put14 m _

theorem op16 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 16)
    {x y : Address} (left : t.regs.get? .x11 = some x)
    (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query out q t [event base 16]
      (writeAdvanced base 16 t .x17 (x + y)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 16 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have h := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 12) (.Regidx 17) x y _ l h (put17 m _)

theorem op18 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 18)
    {x y : Address} (left : t.regs.get? .x15 = some x)
    (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query out q t [event base 18]
      (writeAdvanced base 18 t .x16 (x + y)) := by
  rw [← observe_quiet base 18 t (by decide)]
  apply write_prefix b live.stable live.image 18 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 18 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 18 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 12) (.Regidx 16) x y _ l h (put16 m _)

theorem op22 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 22)
    {x y : Address} (left : t.regs.get? .x15 = some x)
    (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query out q t [event base 22]
      (writeAdvanced base 22 t .x16 (x + y)) := by
  rw [← observe_quiet base 22 t (by decide)]
  apply write_prefix b live.stable live.image 22 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 22 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 22 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 12) (.Regidx 16) x y _ l h (put16 m _)

theorem op20 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 20)
    {x : Address} (left : t.regs.get? .x12 = some x) :
    Prefix p base stop state query out q t [event base 20]
      (writeAdvanced base 20 t .x12 (x + 1#64)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 20 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 12) (.Regidx 12) 1 x l
  exact put12 m _

theorem load_body {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 17)
    (ptr : t.regs.get? .x17 = some address)
    (loan : Borrowed q state query address 1) :
    Prefix p base stop state query out q t [event base 17 (some (address,1))]
      (writeAdvanced base 17 t .x17 ((mappedBytes (p.view t) address 1).setWidth 64)) := by
  rw [← observe17 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 17 live.pc .x17 _ (by decide)
  intro writes safe
  let m := prepared base 17 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready address 1 loan).ordinary
  have src := reg17 m _ (prep_read ptr (prepared_regs_peers base 17 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero address)
    (entry.readUnmasked m ready address 1 loan) mapped
  change (vmem_read (.Regidx 17) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) address 1)) m at access
  rw [mappedBytes_peers p t address 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 0 (.Regidx 17) (.Regidx 17) _ _ (put17 m _) access

end Libp2p.MsProtoPut.RISCV64
