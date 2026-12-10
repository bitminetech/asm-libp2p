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

theorem store_from_RAM_4 {mapping : LinuxMapping} {s : Machine} {base address physical : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 4))
    (word : OrdinaryRead mapping s (sitePC base 4) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 4) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 4 + 2#64) 2 (.InstructionFetch ()))
    (ram : OrdinaryByteWrite (prepared base 4 s) (address + 0#64) physical)
    (pointer : (prepared base 4 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 4]
      (put (patchByte (prepared base 4 s) physical (0#8)) .PC (sequentialTarget base 4)) := by
  have write := output_vmem_from_RAM (byte := 0#8) ram pointer rfl
  have next : (patchByte (prepared base 4 s) physical (0#8)).regs.get? .nextPC =
      some (sequentialTarget base 4) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 4)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_4 image even compressed landing atPC word lower higher write next

theorem store_from_RAM_5 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 5))
    (word : OrdinaryRead mapping s (sitePC base 5) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 5) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 5 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 5 s).regs.get? .x5 = some value)
    (ram : OrdinaryByteWrite (prepared base 5 s) (address + 1#64) physical)
    (pointer : (prepared base 5 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 5]
      (put (patchByte (prepared base 5 s) physical (value.truncate 8)) .PC (sequentialTarget base 5)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 5 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 5) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 5)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_5 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_7 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 7))
    (word : OrdinaryRead mapping s (sitePC base 7) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 7) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 7 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 7 s).regs.get? .x29 = some value)
    (ram : OrdinaryByteWrite (prepared base 7 s) (address + 2#64) physical)
    (pointer : (prepared base 7 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 7]
      (put (patchByte (prepared base 7 s) physical (value.truncate 8)) .PC (sequentialTarget base 7)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 7 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 7) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 7)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_7 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_8 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 8))
    (word : OrdinaryRead mapping s (sitePC base 8) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 8) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 8 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 8 s).regs.get? .x6 = some value)
    (ram : OrdinaryByteWrite (prepared base 8 s) (address + 3#64) physical)
    (pointer : (prepared base 8 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 8]
      (put (patchByte (prepared base 8 s) physical (value.truncate 8)) .PC (sequentialTarget base 8)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 8 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 8) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 8)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_8 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_10 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 10))
    (word : OrdinaryRead mapping s (sitePC base 10) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 10) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 10 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 10 s).regs.get? .x29 = some value)
    (ram : OrdinaryByteWrite (prepared base 10 s) (address + 4#64) physical)
    (pointer : (prepared base 10 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 10]
      (put (patchByte (prepared base 10 s) physical (value.truncate 8)) .PC (sequentialTarget base 10)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 10 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 10) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 10)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_10 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_12 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 12))
    (word : OrdinaryRead mapping s (sitePC base 12) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 12) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 12 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 12 s).regs.get? .x29 = some value)
    (ram : OrdinaryByteWrite (prepared base 12 s) (address + 5#64) physical)
    (pointer : (prepared base 12 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 12]
      (put (patchByte (prepared base 12 s) physical (value.truncate 8)) .PC (sequentialTarget base 12)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 12 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 12) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 12)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_12 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_14 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 14))
    (word : OrdinaryRead mapping s (sitePC base 14) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 14) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 14 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 14 s).regs.get? .x29 = some value)
    (ram : OrdinaryByteWrite (prepared base 14 s) (address + 6#64) physical)
    (pointer : (prepared base 14 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 14]
      (put (patchByte (prepared base 14 s) physical (value.truncate 8)) .PC (sequentialTarget base 14)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 14 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 14) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 14)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_14 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_15 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 15))
    (word : OrdinaryRead mapping s (sitePC base 15) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 15) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 15 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 15 s).regs.get? .x7 = some value)
    (ram : OrdinaryByteWrite (prepared base 15 s) (address + 7#64) physical)
    (pointer : (prepared base 15 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 15]
      (put (patchByte (prepared base 15 s) physical (value.truncate 8)) .PC (sequentialTarget base 15)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 15 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 15) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 15)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_15 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_17 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 17))
    (word : OrdinaryRead mapping s (sitePC base 17) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 17) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 17 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 17 s).regs.get? .x29 = some value)
    (ram : OrdinaryByteWrite (prepared base 17 s) (address + 8#64) physical)
    (pointer : (prepared base 17 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 17]
      (put (patchByte (prepared base 17 s) physical (value.truncate 8)) .PC (sequentialTarget base 17)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 17 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 17) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 17)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_17 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_19 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 19))
    (word : OrdinaryRead mapping s (sitePC base 19) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 19) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 19 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 19 s).regs.get? .x29 = some value)
    (ram : OrdinaryByteWrite (prepared base 19 s) (address + 9#64) physical)
    (pointer : (prepared base 19 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 19]
      (put (patchByte (prepared base 19 s) physical (value.truncate 8)) .PC (sequentialTarget base 19)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 19 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 19) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 19)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_19 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_21 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 21))
    (word : OrdinaryRead mapping s (sitePC base 21) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 21) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 21 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 21 s).regs.get? .x29 = some value)
    (ram : OrdinaryByteWrite (prepared base 21 s) (address + 10#64) physical)
    (pointer : (prepared base 21 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 21]
      (put (patchByte (prepared base 21 s) physical (value.truncate 8)) .PC (sequentialTarget base 21)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 21 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 21) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 21)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_21 value image even compressed landing atPC word lower higher known write next

theorem store_from_RAM_22 {mapping : LinuxMapping} {s : Machine} {base address physical : Address} (value : BitVec 64)
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 22))
    (word : OrdinaryRead mapping s (sitePC base 22) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 22) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 22 + 2#64) 2 (.InstructionFetch ()))
    (known : (prepared base 22 s).regs.get? .x28 = some value)
    (ram : OrdinaryByteWrite (prepared base 22 s) (address + 11#64) physical)
    (pointer : (prepared base 22 s).regs.get? .x14 = some address) :
    Replay base s [siteAt 22]
      (put (patchByte (prepared base 22 s) physical (value.truncate 8)) .PC (sequentialTarget base 22)) := by
  have write := output_vmem_from_RAM (byte := value.truncate 8) ram pointer rfl
  have next : (patchByte (prepared base 22 s) physical (value.truncate 8)).regs.get? .nextPC =
      some (sequentialTarget base 22) := by
    change (Discv5.RISCV64.LinuxRAM.put s .nextPC (sequentialTarget base 22)).regs.get? .nextPC = _
    exact read_put s .nextPC _
  exact store_fetched_22 value image even compressed landing atPC word lower higher known write next

/-- A fetched input load reads its word from an ordinary Linux RAM loan. -/
theorem load_from_RAM_0 {mapping : LinuxMapping} {s : Machine} {base address : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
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
    Replay base s [siteAt 0] (writeAdvanced base 0 s .x5 (mappedBytes mapping address 8)) := by
  apply load_fetched_0 (mappedBytes mapping address 8) image even compressed landing atPC word lower higher
  exact input_vmem_from_RAM_10 status mode atStatus mp user translateMode ram aligned pointer unmasked

/-- A fetched input load reads its word from an ordinary Linux RAM loan. -/
theorem load_from_RAM_1 {mapping : LinuxMapping} {s : Machine} {base address : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 1))
    (word : OrdinaryRead mapping s (sitePC base 1) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 1) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 1 + 2#64) 2 (.InstructionFetch ()))
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : (prepared base 1 s).regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (prepared base 1 s).regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run (prepared base 1 s) = .ok mode (prepared base 1 s))
    (ram : OrdinaryRead mapping (prepared base 1 s) address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : (prepared base 1 s).regs.get? .x11 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (prepared base 1 s) =
      .ok (.Virtaddr address) (prepared base 1 s)) :
    Replay base s [siteAt 1] (writeAdvanced base 1 s .x6 (mappedBytes mapping address 8)) := by
  apply load_fetched_1 (mappedBytes mapping address 8) image even compressed landing atPC word lower higher
  exact input_vmem_from_RAM_11 status mode atStatus mp user translateMode ram aligned pointer unmasked

/-- A fetched input load reads its word from an ordinary Linux RAM loan. -/
theorem load_from_RAM_2 {mapping : LinuxMapping} {s : Machine} {base address : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 2))
    (word : OrdinaryRead mapping s (sitePC base 2) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 2) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 2 + 2#64) 2 (.InstructionFetch ()))
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : (prepared base 2 s).regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (prepared base 2 s).regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run (prepared base 2 s) = .ok mode (prepared base 2 s))
    (ram : OrdinaryRead mapping (prepared base 2 s) address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : (prepared base 2 s).regs.get? .x12 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (prepared base 2 s) =
      .ok (.Virtaddr address) (prepared base 2 s)) :
    Replay base s [siteAt 2] (writeAdvanced base 2 s .x7 (mappedBytes mapping address 8)) := by
  apply load_fetched_2 (mappedBytes mapping address 8) image even compressed landing atPC word lower higher
  exact input_vmem_from_RAM_12 status mode atStatus mp user translateMode ram aligned pointer unmasked

/-- A fetched input load reads its word from an ordinary Linux RAM loan. -/
theorem load_from_RAM_3 {mapping : LinuxMapping} {s : Machine} {base address : Address}
    (image : ImageMapped mapping base) (even : base.toNat % 2 = 0)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (atPC : s.regs.get? .PC = some (sitePC base 3))
    (word : OrdinaryRead mapping s (sitePC base 3) 4 (.InstructionFetch ()))
    (lower : OrdinaryRead mapping s (sitePC base 3) 2 (.InstructionFetch ()))
    (higher : OrdinaryRead mapping s (sitePC base 3 + 2#64) 2 (.InstructionFetch ()))
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : (prepared base 3 s).regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : (prepared base 3 s).regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run (prepared base 3 s) = .ok mode (prepared base 3 s))
    (ram : OrdinaryRead mapping (prepared base 3 s) address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : (prepared base 3 s).regs.get? .x13 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run (prepared base 3 s) =
      .ok (.Virtaddr address) (prepared base 3 s)) :
    Replay base s [siteAt 3] (writeAdvanced base 3 s .x28 (mappedBytes mapping address 8)) := by
  apply load_fetched_3 (mappedBytes mapping address 8) image even compressed landing atPC word lower higher
  exact input_vmem_from_RAM_13 status mode atStatus mp user translateMode ram aligned pointer unmasked

end Libp2p.YamuxHeader.RISCV64
