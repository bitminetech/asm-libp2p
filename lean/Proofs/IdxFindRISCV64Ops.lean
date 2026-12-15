import Proofs.ListOutboundRISCV64Steps
import Proofs.ShellPollSetRISCV64RAM
import Proofs.IdLessRISCV64Support
import Proofs.IdxFindRISCV64Observations
import Proofs.IdxFindRISCV64Scalar

namespace Libp2p.IdxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.ShellRoom.RISCV64 (borrow)
open Sail.ConcurrencyInterfaceV1.PreSail
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (2 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 2 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (2 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (2 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem cell_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address} (src : regidx)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data)) (aligned : address.toNat % 4 = 0)
    (reads : (rX_bits src).run s = .ok base s) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src offset 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  have source : (get_transformed_data_addr src offset (.Load .Data) 4).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := ShellPollSet.RISCV64.four_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem op1 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 1)
    {x y : Address} (left : t.regs.get? .x14 = some x)
    (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query out q t [event base 1]
      (writeAdvanced base 1 t .x14 (x + y)) := by
  rw [← observe_quiet base 1 t (by decide)]
  apply write_prefix b live.stable live.image 1 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 1 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 1 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  have h := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 14) (.Regidx 10) (.Regidx 14) x y _ l h (put14 m _)

theorem op4 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 4)
    {x y : Address} (left : t.regs.get? .x30 = some x)
    (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query out q t [event base 4]
      (writeAdvanced base 4 t .x30 (x + y)) := by
  rw [← observe_quiet base 4 t (by decide)]
  apply write_prefix b live.stable live.image 4 live.pc .x30 _ (by decide)
  intro writes _
  let m := prepared base 4 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 4 t writes
  have l := reg30 m _ (prep_read left regs (by decide))
  have h := reg10 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 30) (.Regidx 10) (.Regidx 30) x y _ l h (put30 m _)

theorem op8 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 8)
    {x : Address} (left : t.regs.get? .x11 = some x) :
    Prefix p base stop state query out q t [event base 8]
      (writeAdvanced base 8 t .x16 (x + (48 : Address))) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x16 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg11 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 16) (48) x l
  exact put16 m _

theorem op9 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 9)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 9]
      (writeAdvanced base 9 t .x5 (x <<< (2 : Nat))) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact execute_slli m _ (.Regidx 28) (.Regidx 5) x l (put5 m _)

theorem op10 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 10)
    {x y : Address} (left : t.regs.get? .x5 = some x)
    (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query out q t [event base 10]
      (writeAdvanced base 10 t .x5 (x + y)) := by
  rw [← observe_quiet base 10 t (by decide)]
  apply write_prefix b live.stable live.image 10 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 10 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 10 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  have h := reg14 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 5) (.Regidx 14) (.Regidx 5) x y _ l h (put5 m _)

theorem op13 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 13)
    {x : Address} (left : t.regs.get? .x17 = some x) :
    Prefix p base stop state query out q t [event base 13]
      (writeAdvanced base 13 t .x17 (x + (-1 : Address))) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x17 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 17) (.Regidx 17) (-1) x l
  exact put17 m _

theorem op14 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 14)
    {x y : Address} (left : t.regs.get? .x17 = some x)
    (right : t.regs.get? .x29 = some y) :
    Prefix p base stop state query out q t [event base 14]
      (writeAdvanced base 14 t .x13 (x * y)) := by
  rw [← observe_quiet base 14 t (by decide)]
  apply write_prefix b live.stable live.image 14 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 14 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 14 t writes
  have l := reg17 m _ (prep_read left regs (by decide))
  have h := reg29 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 17) (.Regidx 29) (.Regidx 13) x y _ l h (put13 m _)

theorem op15 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 15)
    {x y : Address} (left : t.regs.get? .x13 = some x)
    (right : t.regs.get? .x30 = some y) :
    Prefix p base stop state query out q t [event base 15]
      (writeAdvanced base 15 t .x13 (x + y)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x13 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg13 m _ (prep_read left regs (by decide))
  have h := reg30 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 13) (.Regidx 30) (.Regidx 13) x y _ l h (put13 m _)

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
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 27]
      (writeAdvanced base 27 t .x28 (x + (1 : Address))) := by
  rw [← observe_quiet base 27 t (by decide)]
  apply write_prefix b live.stable live.image 27 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 27 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 27 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  apply ShellSize.RISCV64.execute_addi m _ (.Regidx 28) (.Regidx 28) (1) x l
  exact put28 m _

theorem op28 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 28)
    {x y : Address} (left : t.regs.get? .x28 = some x)
    (right : t.regs.get? .x31 = some y) :
    Prefix p base stop state query out q t [event base 28]
      (writeAdvanced base 28 t .x5 (borrow x y)) := by
  rw [← observe_quiet base 28 t (by decide)]
  apply write_prefix b live.stable live.image 28 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 28 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 28 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  have h := reg31 m _ (prep_read right regs (by decide))
  exact ShellRoom.RISCV64.execute_sltu m _ (.Regidx 28) (.Regidx 31) (.Regidx 5) x y l h (put5 m _)

theorem op29 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 29)
    {x y : Address} (left : t.regs.get? .x28 = some x)
    (right : t.regs.get? .x5 = some y) :
    Prefix p base stop state query out q t [event base 29]
      (writeAdvanced base 29 t .x28 (x * y)) := by
  rw [← observe_quiet base 29 t (by decide)]
  apply write_prefix b live.stable live.image 29 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 29 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 29 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  have h := reg5 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 28) (.Regidx 5) (.Regidx 28) x y _ l h (put28 m _)

theorem load_query {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 22)
    (ptr : t.regs.get? .x7 = some address)
    (loan : Borrowed q state query address 1) :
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
    (loan : Borrowed q state query (address + 8#64) 1) :
    Prefix p base stop state query out q t [event base 23 (some (address + 8#64,1))]
      (writeAdvanced base 23 t .x10 ((mappedBytes (p.view t) (address + 8#64) 1).setWidth 64)) := by
  rw [← observe23 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 23 live.pc .x10 _ (by decide)
  intro writes safe
  let m := prepared base 23 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode atStatus mp user trans
    (entry.read m ready (address + 8#64) 1 loan).ordinary
  have src := reg10 m _ (prep_read ptr (prepared_regs_peers base 23 t writes) (by decide))
  have access := IdLess.RISCV64.vmem_read_address src (show address + 8#64 = address + 8#64 from rfl)
    (entry.readUnmasked m ready (address + 8#64) 1 loan) mapped
  change (vmem_read (.Regidx 10) 8 1 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) (address + 8#64) 1)) m at access
  rw [mappedBytes_peers p t (address + 8#64) 1 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact IdLess.RISCV64.execute_load_byte m 8 (.Regidx 10) (.Regidx 10) _ _ (put10 m _) access

theorem load_slot {p : Placement} {s t : Machine} {base state query out stop address : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (live : Live p s base t 11)
    (ptr : t.regs.get? .x5 = some address) (aligned : address.toNat % 4 = 0)
    (loan : Borrowed q state query address 4) :
    Prefix p base stop state query out q t [event base 11 (some (address,4))]
      (writeAdvanced base 11 t .x17 ((mappedBytes (p.view t) address 4).setWidth 64)) := by
  rw [← observe11 _ _ _ ptr]
  apply write_prefix entry live.stable live.image 11 live.pc .x17 _ (by decide)
  intro writes safe
  let m := prepared base 11 (applyPeerWrites t writes)
  have ready : Stable p s m := ((local_context live.stable live.image writes safe).1).put .nextPC _ rfl
  obtain ⟨status, mode, atStatus, mp, user, trans⟩ := entry.dataProfile m ready
  have src := reg5 m _ (prep_read ptr (prepared_regs_peers base 11 t writes) (by decide))
  have access := cell_vmem_from_RAM (.Regidx 5) status mode atStatus mp user trans
    (entry.read m ready address 4 loan).ordinary aligned src (BitVec.add_zero address)
    (entry.readUnmasked m ready address 4 loan)
  change (vmem_read (.Regidx 5) 0 4 (.Load .Data) false false false).run m =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) address 4)) m at access
  rw [mappedBytes_peers p t address 4 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at access
  exact ListOutbound.RISCV64.execute_load32 m (.Regidx 5) (.Regidx 17) _ _ (put17 m _) access

end Libp2p.IdxFind.RISCV64
