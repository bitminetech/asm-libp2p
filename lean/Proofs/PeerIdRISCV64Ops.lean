import Proofs.IdLessRISCV64Support
import Proofs.PeerIdRISCV64Observations
import Proofs.PeerIdRISCV64Scalar

namespace Libp2p.PeerId.RISCV64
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

theorem op4 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 4)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query out q t [event base 4]
      (writeAdvanced base 4 t .x14 (x + 4#64)) := by
  rw [← observe_quiet base 4 t (by decide)]
  apply write_prefix b live.stable live.image 4 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 4 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 4 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 14) 4 x l
  exact put14 m _

theorem op8 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 8)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query out q t [event base 8]
      (writeAdvanced base 8 t .x14 (x + (-31#64))) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 14) (-31) x l
  exact put14 m _

theorem op13 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 13)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query out q t [event base 13]
      (writeAdvanced base 13 t .x14 (x + 6#64)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 14) 6 x l
  exact put14 m _

theorem op15 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 15)
    {x : Address} (left : t.regs.get? .x12 = some x) :
    Prefix p base stop state query out q t [event base 15]
      (writeAdvanced base 15 t .x15 (x + 14#64)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 12) (.Regidx 15) 14 x l
  exact put15 m _

theorem op18 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 18)
    {x y : Address} (left : t.regs.get? .x11 = some x)
    (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query out q t [event base 18]
      (writeAdvanced base 18 t .x17 (x + y)) := by
  rw [← observe_quiet base 18 t (by decide)]
  apply write_prefix b live.stable live.image 18 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 18 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 18 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  have h := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 11) (.Regidx 12) (.Regidx 17) x y _ l h (put17 m _)

theorem op20 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 20)
    {x y : Address} (left : t.regs.get? .x15 = some x)
    (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query out q t [event base 20]
      (writeAdvanced base 20 t .x16 (x + y)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 20 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg12 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 12) (.Regidx 16) x y _ l h (put16 m _)

theorem op22 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 22)
    {x : Address} (left : t.regs.get? .x12 = some x) :
    Prefix p base stop state query out q t [event base 22]
      (writeAdvanced base 22 t .x12 (x + 1#64)) := by
  rw [← observe_quiet base 22 t (by decide)]
  apply write_prefix b live.stable live.image 22 live.pc .x12 _ (by decide)
  intro writes _
  let m := prepared base 22 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 22 t writes
  have l := reg12 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 12) (.Regidx 12) 1 x l
  exact put12 m _

theorem load_body {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 19)
    (ptr : t.regs.get? .x17 = some address)
    (loan : Borrowed q state query address 1) :
    Prefix p base stop state query out q t [event base 19 (some (address,1))]
      (writeAdvanced base 19 t .x17 ((mappedBytes (p.view t) address 1).setWidth 64)) := by
  rw [← observe19 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 19 live.pc .x17 _ (by decide)
  intro writes safe
  let m := prepared base 19 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready address 1 loan).ordinary
  have src := reg17 m _ (prep_read ptr (prepared_regs_peers base 19 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero address)
    (entry.readUnmasked m ready address 1 loan) mapped
  change (vmem_read (.Regidx 17) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) address 1)) m at access
  rw [mappedBytes_peers p t address 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 0 (.Regidx 17) (.Regidx 17) _ _ (put17 m _) access

end Libp2p.PeerId.RISCV64
