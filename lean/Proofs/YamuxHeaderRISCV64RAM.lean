import Proofs.YamuxHeaderRISCV64Fetch
import Proofs.Discv5IPLANRISCV64RAM

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Ordinary Linux RAM grants produce the eight-byte Sail load through x10. -/
theorem input_vmem_from_RAM_10 {mapping : LinuxMapping} {s : Machine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x10 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 10#5) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have reads : (rX_bits (.Regidx 10#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 address pointer]
  have source : (get_transformed_data_addr (.Regidx 10#5) 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      BitVec.add_zero, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

/-- Ordinary Linux RAM grants produce the eight-byte Sail load through x10. -/
theorem input_vmem_from_RAM_11 {mapping : LinuxMapping} {s : Machine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 11#5) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have reads : (rX_bits (.Regidx 11#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address pointer]
  have source : (get_transformed_data_addr (.Regidx 11#5) 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      BitVec.add_zero, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

/-- Ordinary Linux RAM grants produce the eight-byte Sail load through x10. -/
theorem input_vmem_from_RAM_12 {mapping : LinuxMapping} {s : Machine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x12 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 12#5) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have reads : (rX_bits (.Regidx 12#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have source : (get_transformed_data_addr (.Regidx 12#5) 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      BitVec.add_zero, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

/-- Ordinary Linux RAM grants produce the eight-byte Sail load through x10. -/
theorem input_vmem_from_RAM_13 {mapping : LinuxMapping} {s : Machine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x13 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read (.Regidx 13#5) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have reads : (rX_bits (.Regidx 13#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 address pointer]
  have source : (get_transformed_data_addr (.Regidx 13#5) 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      BitVec.add_zero, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

/-- The single-byte physical patch performed by an ordinary RAM store. -/
def patchByte (s : Machine) (physical : BitVec 64) (byte : BitVec 8) : Machine :=
  { s with mem := s.mem.insert physical.toNat byte }

/-- Stable translation, permission and data grants for one writable RAM byte. -/
structure OrdinaryByteWrite (s : Machine) (address physical : BitVec 64) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 1 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ byte : BitVec 8,
    (mem_write_value (.Physaddr physical) 1 byte (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchByte s physical byte)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (translationMode .User).run s = .ok mode s

theorem byte_aligned (address : Address) : is_aligned_vaddr (.Virtaddr address) 1 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 1 == 0) = true
  simp

theorem byte_single_page (s : Machine) (address : Address) :
    (split_on_page_boundary address 1).run s = .ok (1, 0) s := by
  unfold split_on_page_boundary
  simp [Sail.BitVec.addInt, Sail.BitVec.subInt, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem virtualByteWrite {s : Machine} {address physical : Address}
    (ram : OrdinaryByteWrite s address physical) (word : BitVec 8) :
    (vmem_write_addr (.Virtaddr address) 1 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchByte s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := byte_aligned address
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := byte_single_page s address
  have data := ram.data word
  have low : Sail.BitVec.extractLsb word 7 0 = word := by
    change word.extractLsb' 0 8 = word
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]


/-- A base pointer, offset and ordinary RAM grant produce one Sail byte write. -/
theorem output_vmem_from_RAM {s : Machine} {base offset address physical : Address} {byte : BitVec 8}
    (ram : OrdinaryByteWrite s address physical)
    (pointer : s.regs.get? .x14 = some base) (effective : base + offset = address) :
    (vmem_write (.Regidx 14#5) offset 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchByte s physical byte) := by
  have read : (rX_bits (.Regidx 14#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 base pointer]
  have unmasked := ram.unmasked
  have writes := virtualByteWrite ram byte
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

end Libp2p.YamuxHeader.RISCV64
