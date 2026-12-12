import Proofs.SeenDeliveredRISCV64Path
import Proofs.ShellPollEventsRISCV64RAM

namespace Libp2p.SeenDelivered.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

theorem half_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address} (src : regidx)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 2 (.Load .Data)) (aligned : address.toNat % 2 = 0)
    (reads : (rX_bits src).run s = .ok base s) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src offset 2 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 2)) s := by
  have source : (get_transformed_data_addr src offset (.Load .Data) 2).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := ShellPollEvents.RISCV64.half_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem half_for_boundary {placement : Placement} {s t : Machine}
    {base state query output stop address ptr : Address} {count : Nat}
    (boundary : Boundary placement s base state query output stop count)
    (stable : Stable placement s t)
    (loan : Borrowed state query count address 2)
    (aligned : address.toNat % 2 = 0)
    (reads : (rX_bits (.Regidx 11)).run t = .ok ptr t)
    (location : ptr + 0#64 = address) :
    (vmem_read (.Regidx 11) 0#64 2 (.Load .Data) false false false).run t =
      .ok (.Ok (mappedBytes (placement.view t) address 2)) t := by
  obtain ⟨status, mode, mstatus, mprv, user, translation⟩ := boundary.dataProfile t stable
  exact half_vmem_from_RAM (.Regidx 11) status mode mstatus mprv user translation
    (boundary.read t stable address 2 loan).ordinary aligned reads location
    (boundary.readUnmasked t stable address 2 loan)

private theorem load16 (s t : Machine) (dest : regidx) (word : BitVec 16)
    (read : (vmem_read (.Regidx 11) 0#64 2 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (write : (wX_bits dest (word.zeroExtend 64)).run s = .ok () t) :
    (executeScalar (.LOAD (0, .Regidx 11, dest, true, 2))).run s = .ok (.Retire_Success ()) t :=
  ShellAddress.RISCV64.executeUnsignedLoad s t 0 (.Regidx 11) dest 2 (Or.inl rfl) word read write

theorem slot_prefix {placement : Placement} {s t : Machine} {base state query output stop address ptr : Address}
    {count : Nat}
    (boundary : Boundary placement s base state query output stop count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 14) (pc : t.regs.get? .PC = some (sitePC base i))
    (dst : regidx)
    (encoded : (siteAt i).scalar = .LOAD (0, .Regidx 11, dst, true, 2))
    (location : ptr + 0#64 = address)
    (loan : Borrowed state query count address 2) (aligned : address.toNat % 2 = 0)
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits (.Regidx 11)).run u = .ok ptr u)
    (target : Register) (width : RegisterType target = Address) (notNext : Register.nextPC ≠ target)
    (sets : ∀ (machine : Machine) (value : Address),
      (wX_bits dst value).run machine = .ok () (put machine target (width.symm ▸ value))) :
    Prefix placement base stop state query output count t [siteObservation base i t] (writeAdvanced base i t target
      (width.symm ▸ (mappedBytes (placement.view t) address 2).zeroExtend 64)) := by
  apply write_prefix boundary stable image i pc target _ notNext
  intro writes safe
  let before := prepared base i (applyPeerWrites t writes)
  have ready : Stable placement s before := ((local_context stable image writes safe).1).put .nextPC _ rfl
  have read := half_for_boundary boundary ready loan aligned
    (source before (prepared_regs_peers base i t writes)) location
  change (vmem_read (.Regidx 11) 0#64 2 (.Load .Data) false false false).run before =
    .ok (.Ok (mappedBytes (placement.view (applyPeerWrites t writes)) address 2)) before at read
  rw [mappedBytes_peers placement t address 2 writes (fun w h => (safe w h).2.2.1 _ _ loan)] at read
  rw [encoded]
  exact load16 _ _ _ _ read (sets _ _)


theorem add_prefix {placement : Placement} {s t : Machine}
    {base state query output stop : Address} {count : Nat}
    (boundary : Boundary placement s base state query output stop count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 14) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (value : Address)
    (encoded : (siteAt i).scalar = .ITYPE (imm, src, dst, .ADDI))
    (source : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits src).run u = .ok value u)
    (target : Register) (width : RegisterType target = Address) (notNext : Register.nextPC ≠ target)
    (sets : ∀ (machine : Machine) (v : Address),
      (wX_bits dst v).run machine = .ok () (put machine target (width.symm ▸ v))) :
    Prefix placement base stop state query output count t [siteObservation base i t]
      (writeAdvanced base i t target (width.symm ▸ (value + sign_extend (m := 64) imm))) := by
  apply write_prefix boundary stable image i pc target _ notNext
  intro writes safe
  rw [encoded]
  exact ShellSize.RISCV64.execute_addi _ _ src dst imm value
    (source _ (prepared_regs_peers base i t writes)) (sets _ _)

end Libp2p.SeenDelivered.RISCV64
