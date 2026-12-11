import Proofs.PeerOtherRISCV64Steps
import Proofs.ShellSizeRISCV64RAM
import Proofs.ShellPollSetRISCV64RAM
import Proofs.TopicTidyRISCV64Steps

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellPollSet.RISCV64 (four_vmem_from_RAM)

theorem phase_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address} (src : regidx)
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
  have mappedRead := four_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem field_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address base offset : Address} (src : regidx)
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (reads : (rX_bits src).run s = .ok base s) (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (vmem_read src offset 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
  have source : (get_transformed_data_addr src offset (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      sum, unmasked]
  have mappedRead := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mp user translateMode ram aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem result_vmem_from_RAM {s : Machine} {address physical word : Address}
    (grant : Libp2p.VarintLength.RISCV64.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (known : (rX_bits (.Regidx 12)).run s = .ok address s) :
    (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (Libp2p.VarintLength.RISCV64.patchWord s physical word) :=
  Libp2p.TopicTidy.RISCV64.wordStoreRAM word grant aligned known

end Libp2p.PeerOther.RISCV64
