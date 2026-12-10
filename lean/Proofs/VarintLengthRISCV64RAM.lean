import Proofs.VarintLengthRISCV64Fetch
import Proofs.Discv5IPLANRISCV64RAM

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Ordinary Linux RAM grants produce the eight-byte Sail load through x10. -/
theorem input_vmem_from_RAM {mapping : LinuxMapping} {s : Machine} {address : Address}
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

theorem virtualWordWrite {s : Machine} {address physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0) (word : Address) :
    (vmem_write_addr (.Virtaddr address) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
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

/-- An aligned output pointer and ordinary RAM grant produce the Sail store. -/
theorem output_vmem_from_RAM {s : Machine} {address physical word : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some address) :
    (vmem_write (.Regidx 11#5) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have read : (rX_bits (.Regidx 11#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address pointer]
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-- The fetched input load reads the little-endian word from a Linux RAM loan. -/
theorem load_from_RAM {mapping : LinuxMapping} {s : Machine} {base address : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 0))
    (word : OrdinaryRead mapping s (sitePC base 0) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 0) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 0 + 2#64) 2 (.InstructionFetch ()))
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : (prepared base 0 s).regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (prepared base 0 s).regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run (prepared base 0 s) = .ok mode (prepared base 0 s))
    (ram : OrdinaryRead mapping (prepared base 0 s) address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : (prepared base 0 s).regs.get? .x10 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (prepared base 0 s) =
      .ok (.Virtaddr address) (prepared base 0 s)) :
    Replay base s [observe base (siteAt 0) s]
      (writeAdvanced base 0 s .x5 (mappedBytes mapping address 8)) := by
  apply load_fetched (mappedBytes mapping address 8) image even profile atPC word lower higher
  exact input_vmem_from_RAM status mode atStatus mp user translateMode ram aligned pointer unmasked

/-- The fetched output store writes the result through the Linux RAM loan. -/
theorem store_from_RAM {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : Address)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0) (profile : DecodeProfile s)
    (atPC : s.regs.get? .PC = some (sitePC base 7)) (known : s.regs.get? .x6 = some value)
    (word : OrdinaryRead mapping s (sitePC base 7) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 7) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 7 + 2#64) 2 (.InstructionFetch ()))
    (ram : OrdinaryWordWrite (prepared base 7 s) address physical) (aligned : address.toNat % 8 = 0)
    (pointer : (prepared base 7 s).regs.get? .x11 = some address) :
    Replay base s [observe base (siteAt 7) s]
      (put (patchWord (prepared base 7 s) physical value) .PC (sequentialTarget base 7)) := by
  have write := output_vmem_from_RAM (word := value) ram aligned pointer
  have next : (patchWord (prepared base 7 s) physical value).regs.get? .nextPC =
      some (sequentialTarget base 7) := by
    simpa [patchWord, patchByte, prepared] using read_put s .nextPC (sequentialTarget base 7)
  exact store_fetched value image even profile atPC known word lower higher write next

end Libp2p.VarintLength.RISCV64
