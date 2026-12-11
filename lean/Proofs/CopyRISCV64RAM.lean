import Proofs.CopyRISCV64Retire
import Proofs.RISCV64LinuxRAMData
import Proofs.VarintPutRISCV64RAM

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite OrdinaryByteWrite patchWord patchByte
  virtualWordWrite virtualByteWrite)

structure UserRAM (s : Machine) : Prop where
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translation : ∃ mode, (translationMode .User).run s = .ok mode s

theorem readRAM {mapping : LinuxMapping} {s : Machine} {ptr : regidx}
    {base offset address : Address} {width : Nat}
    (read : (rX_bits ptr).run s = .ok base s)
    (sum : base + offset = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (grant : OrdinaryRead mapping s address width (.Load .Data))
    (profile : UserRAM s)
    (widthOK : width = 1 ∨ width = 8)
    (aligned : width = 8 → address.toNat % 8 = 0) :
    (vmem_read ptr offset width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address width)) s := by
  obtain ⟨status, known, mp⟩ := profile.mstatus
  obtain ⟨mode, translate⟩ := profile.translation
  have source : (get_transformed_data_addr ptr offset (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read, sum, unmasked]
  have mappedRead : (vmem_read_addr (.Virtaddr address) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address width)) s := by
    rcases widthOK with rfl | rfl
    · exact byte_vmem_from_RAM status mode known mp profile.user translate grant
    · exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode known mp profile.user translate grant (aligned rfl)
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

theorem wordStoreRAM {s : Machine} {address physical : Address} (word : BitVec 64)
    (grant : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (known : (rX_bits (.Regidx 12#5)).run s = .ok address s) :
    (vmem_write (.Regidx 12#5) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have source : (get_transformed_data_addr (.Regidx 12#5) 0#64 (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      known, BitVec.add_zero, grant.unmasked]
  have written := virtualWordWrite grant aligned word
  simp only [EStateM.run] at source written
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, written]

theorem byteStoreRAM {s : Machine} {address physical : Address} (byte : BitVec 8)
    (grant : OrdinaryByteWrite s address physical)
    (known : (rX_bits (.Regidx 12#5)).run s = .ok address s) :
    (vmem_write (.Regidx 12#5) 0#64 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchByte s physical byte) := by
  have source : (get_transformed_data_addr (.Regidx 12#5) 0#64 (.Store .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      known, BitVec.add_zero, grant.unmasked]
  have written := virtualByteWrite grant byte
  simp only [EStateM.run] at source written
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, written]

end Libp2p.Copy.RISCV64
