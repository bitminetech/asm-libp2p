import Models.FanoutListRISCV64Board
import Proofs.PeerConnsRISCV64RAM
import Proofs.MuxRstRISCV64RAM
import Proofs.VarintLengthRISCV64RAM
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)
open MuxRst.RISCV64 (patchU32)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.IPLAN.RISCV64 (read_word_single_page read_word_aligned)
open ShellPollSet.RISCV64 (read_four_single_page read_four_aligned)
open MuxRst.RISCV64 (store_u32_aligned store_u32_single_page)

theorem word_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .Machine)
    (translateMode : (translationMode .Machine).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data))
    (aligned : address.toNat % 8 = 0) :
    (vmem_read_addr (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 8)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .Machine).run s = .ok .Machine s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_word_single_page s address aligned
  have align := read_word_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .Machine user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

theorem four_vmem_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .Machine)
    (translateMode : (translationMode .Machine).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data))
    (aligned : address.toNat % 4 = 0) :
    (vmem_read_addr (.Virtaddr address) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  have permission : (translate_and_read_value (.Virtaddr address) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr physical, mappedBytes mapping address 4)) s := by
    simp [translate_and_read_value, addr, read]
  have effective : (effectivePrivilege (.Load .Data) status .Machine).run s = .ok .Machine s := by
    simp [effectivePrivilege, mp]
  have stepPage := read_four_single_page s address aligned
  have align := read_four_aligned address aligned
  have hStatus := run_read s .mstatus status atStatus
  have hUser := run_read s .cur_privilege .Machine user
  simp only [EStateM.run] at permission effective stepPage hStatus hUser translateMode
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, align, stepPage, hStatus, hUser, effective, translateMode, permission,
    Functions.not, sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

theorem phase_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address} (src : regidx)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .Machine)
    (translateMode : (translationMode .Machine).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 4 (.Load .Data)) (aligned : address.toNat % 4 = 0)
    (reads : (rX_bits src).run s = .ok base s) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src offset 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 4)) s := by
  have source : (get_transformed_data_addr src offset (.Load .Data) 4).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := four_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem field_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address} (src : regidx)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .Machine)
    (translateMode : (translationMode .Machine).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (reads : (rX_bits src).run s = .ok base s) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src offset 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have source : (get_transformed_data_addr src offset (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]


theorem virtualWordWrite {s : Machine} {address physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0) (word : Address) :
    (vmem_write_addr (.Virtaddr address) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .Machine ram.machineMode
  have priv : (effectivePrivilege (.Store .Data) status .Machine).run s = .ok .Machine s := by
    simp [effectivePrivilege, userPrivilege]
  have align := Discv5.IPLAN.RISCV64.read_word_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := Discv5.IPLAN.RISCV64.read_word_single_page s address aligned
  have data := ram.data word
  have low : Sail.BitVec.extractLsb word 63 0 = word := by
    change word.extractLsb' 0 64 = word
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem virtualU32Write {s : Machine} {address physical : Address}
    (ram : OrdinaryU32Write s address physical) (aligned : address.toNat % 4 = 0) (word : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchU32 s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .Machine ram.machineMode
  have priv : (effectivePrivilege (.Store .Data) status .Machine).run s = .ok .Machine s := by
    simp [effectivePrivilege, userPrivilege]
  have align := store_u32_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := store_u32_single_page s address aligned
  have data := ram.data word
  have low : Sail.BitVec.extractLsb word 31 0 = word := by
    change word.extractLsb' 0 32 = word
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem vmem_write_U32 {s : Machine} {address physical : Address}
    (dst : regidx) (value : BitVec 32) (ram : OrdinaryU32Write s address physical)
    (aligned : address.toNat % 4 = 0)
    (read : (rX_bits dst).run s = .ok address s) :
    (vmem_write dst 0#64 4 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchU32 s physical value) := by
  have unmasked := ram.unmasked
  have writes := virtualU32Write ram aligned value
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]


theorem output_vmem {s : Machine} {pointer address physical value : Address} {dst : regidx} (disp : BitVec 12)
    (effective : pointer + sign_extend (m := 64) disp = address)
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (read : (rX_bits dst).run s = .ok pointer s) :
    (vmem_write dst (sign_extend (m := 64) disp) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned value
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]


end Libp2p.Candidates.RISCV64.OnBoard
