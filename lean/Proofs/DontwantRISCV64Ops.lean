import Proofs.ObservedRISCV64
import Proofs.ListOutboundRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.IdLessRISCV64Support
import Proofs.DontwantRISCV64Observations
import Proofs.DontwantRISCV64Scalar

namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.ShellRoom.RISCV64 (borrow)
open Sail.ConcurrencyInterfaceV1.PreSail
theorem op2 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 2)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x28 = some y) :
    Prefix p base stop state query out q t [event base 2]
      (writeAdvanced base 2 t .x14 (x * y)) := by
  rw [← observe_quiet base 2 t (by decide)]
  apply write_prefix b live.stable live.image 2 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 2 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 2 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg28 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 14) (.Regidx 28) (.Regidx 14) x y _ l h (put14 m _)

theorem op5 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 5)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x29 = some y) :
    Prefix p base stop state query out q t [event base 5]
      (writeAdvanced base 5 t .x14 (x * y)) := by
  rw [← observe_quiet base 5 t (by decide)]
  apply write_prefix b live.stable live.image 5 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 5 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 5 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg29 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 14) (.Regidx 29) (.Regidx 14) x y _ l h (put14 m _)

theorem op6 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 6)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query out q t [event base 6]
      (writeAdvanced base 6 t .x13 (x + y)) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg14 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 14) (.Regidx 13) x y _ l h (put13 m _)

theorem op7 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 7)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query out q t [event base 7]
      (writeAdvanced base 7 t .x13 (x + y)) := by
  rw [← observe_quiet base 7 t (by decide)]
  apply write_prefix b live.stable live.image 7 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 7 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 7 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 10) (.Regidx 13) x y _ l h (put13 m _)

theorem op9 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 9)
    {x y : Address} (left : 0#64 = x)
    (right : t.regs.get? .x11 = some y) :
    Prefix p base stop state query out q t [event base 9]
      (writeAdvanced base 9 t .x16 (x + y)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  subst x
  have l := read_x0 m
  have h := reg11 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 0) (.Regidx 11) (.Regidx 16) 0 y _ l h (put16 m _)

theorem op16 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 16)
    {x y : Address} (left : t.regs.get? .x30 = some x)
    (right : t.regs.get? .x5 = some y) :
    Prefix p base stop state query out q t [event base 16]
      (writeAdvanced base 16 t .x5 (x - y)) := by
  rw [← observe_quiet base 16 t (by decide)]
  apply write_prefix b live.stable live.image 16 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 16 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 16 t writes
  have l := reg30 m _ (prep_read left regs (by decide))
  have h := reg5 m _ (prep_read right regs (by decide))
  exact Observed.RISCV64.execute_sub m _ (.Regidx 5) (.Regidx 30) (.Regidx 5) x y l h (put5 m _)

theorem op20 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 20)
    {x y : Address} (left : t.regs.get? .x16 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 20]
      (writeAdvanced base 20 t .x7 (x + y)) := by
  rw [← observe_quiet base 20 t (by decide)]
  apply write_prefix b live.stable live.image 20 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 20 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 20 t writes
  have l := reg16 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 6) (.Regidx 7) x y _ l h (put7 m _)

theorem op21 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 21)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x6 = some y) :
    Prefix p base stop state query out q t [event base 21]
      (writeAdvanced base 21 t .x10 (x + y)) := by
  rw [← observe_quiet base 21 t (by decide)]
  apply write_prefix b live.stable live.image 21 live.pc .x10 _ (by decide)
  intro writes _
  let m := prepared base 21 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 21 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg6 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 6) (.Regidx 10) x y _ l h (put10 m _)

theorem op25 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 25)
    {x : Address} (left : t.regs.get? .x6 = some x) :
    Prefix p base stop state query out q t [event base 25]
      (writeAdvanced base 25 t .x6 (x + (1 : Address))) := by
  rw [← observe_quiet base 25 t (by decide)]
  apply write_prefix b live.stable live.image 25 live.pc .x6 _ (by decide)
  intro writes _
  let m := prepared base 25 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 25 t writes
  have l := reg6 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 6) (.Regidx 6) (1) x l
  exact put6 m _

theorem op27 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 27)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query out q t [event base 27]
      (writeAdvanced base 27 t .x13 (x + (48 : Address))) := by
  rw [← observe_quiet base 27 t (by decide)]
  apply write_prefix b live.stable live.image 27 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 27 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 27 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 13) 48 x l
  exact put13 m _

theorem op28 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 28)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 28]
      (writeAdvanced base 28 t .x28 (x + (-1 : Address))) := by
  rw [← observe_quiet base 28 t (by decide)]
  apply write_prefix b live.stable live.image 28 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 28 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 28 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 28) (.Regidx 28) (-1) x l
  exact put28 m _

theorem load_query {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 22)
    (ptr : t.regs.get? .x7 = some address)
    (loan : Borrowed q state query out address 1) :
    Prefix p base stop state query out q t [event base 22 (some (address,1))]
      (writeAdvanced base 22 t .x7 ((mappedBytes (p.view t) address 1).setWidth 64)) := by
  rw [← observe22 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 22 live.pc .x7 _ (by decide)
  intro writes safe
  let m := prepared base 22 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready address 1 loan).ordinary
  have src := reg7 m _ (prep_read ptr (prepared_regs_peers base 22 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero address)
    (entry.readUnmasked m ready address 1 loan) mapped
  change (vmem_read (.Regidx 7) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) address 1)) m at access
  rw [mappedBytes_peers p t address 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 0 (.Regidx 7) (.Regidx 7) _ _ (put7 m _) access

theorem load_record {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 23)
    (ptr : t.regs.get? .x10 = some address)
    (loan : Borrowed q state query out (address + 16#64) 1) :
    Prefix p base stop state query out q t [event base 23 (some (address + 16#64,1))]
      (writeAdvanced base 23 t .x10 ((mappedBytes (p.view t) (address + 16#64) 1).setWidth 64)) := by
  rw [← observe23 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 23 live.pc .x10 _ (by decide)
  intro writes safe
  let m := prepared base 23 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready (address + 16#64) 1 loan).ordinary
  have src := reg10 m _ (prep_read ptr (prepared_regs_peers base 23 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (show address + 16#64 = address + 16#64 from rfl)
    (entry.readUnmasked m ready (address + 16#64) 1 loan) mapped
  change (vmem_read (.Regidx 10) 16 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) (address + 16#64) 1)) m at access
  rw [mappedBytes_peers p t (address + 16#64) 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 16 (.Regidx 10) (.Regidx 10) _ _ (put10 m _) access

end Libp2p.Dontwant.RISCV64
