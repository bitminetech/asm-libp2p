import Proofs.VarintPutRISCV64
import Proofs.Discv5IPLANRISCV64RAM

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

/-- The ordinary Linux RAM edge stores the eight little-endian bytes. -/
def patchByte (s : Machine) (physical : BitVec 64) (byte : BitVec 8) : Machine :=
  { s with mem := s.mem.insert physical.toNat byte }

def patchWord (s : Machine) (physical value : BitVec 64) : Machine :=
  (List.range 8).foldl
    (fun m i => patchByte m (physical + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) s

theorem patchWord_regs (s : Machine) (physical value : BitVec 64) :
    (patchWord s physical value).regs = s.regs := by
  unfold patchWord
  generalize hi : List.range 8 = indices
  clear hi
  induction indices generalizing s with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.foldl_cons]
    exact ih _

theorem patchWord_mem_congr (s t : Machine) (physical value : BitVec 64) (same : s.mem = t.mem) :
    (patchWord s physical value).mem = (patchWord t physical value).mem := by
  unfold patchWord
  generalize hi : List.range 8 = indices
  clear hi
  induction indices generalizing s t with
  | nil => exact same
  | cons head tail ih =>
    simp only [List.foldl_cons]
    apply ih
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]

/-- Stable ordinary RAM, translation and permission grants for one output word. -/
structure OrdinaryWordWrite (s : Machine) (address physical : BitVec 64) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 8 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ word : BitVec 64,
    (mem_write_value (.Physaddr physical) 8 word (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchWord s physical word)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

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

/-- The encoder's load follows from an aligned ordinary RAM input. -/
theorem execute_load_from_RAM {mapping : LinuxMapping} {s : Machine} {address : Address}
    (status : BitVec 64) (mode : SATPMode)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translateMode : (translationMode .User).run s = .ok mode s)
    (ram : OrdinaryRead mapping s address 8 (.Load .Data)) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x10 = some address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s) :
    (execute_LOAD 0 (.Regidx 10) (.Regidx 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 (mappedBytes mapping address 8)) := by
  exact execute_load s _ (input_vmem_from_RAM status mode atStatus mp user translateMode ram aligned pointer unmasked)

/-- The final length store follows from an aligned ordinary RAM output. -/
theorem execute_store_from_RAM {s : Machine} {address physical word : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some address) (known : s.regs.get? .x13 = some word) :
    (execute_STORE 0 (.Regidx 13) (.Regidx 11) 8).run s =
      .ok (.Retire_Success ()) (patchWord s physical word) := by
  exact execute_store s _ word known (output_vmem_from_RAM ram aligned pointer)

/-- Output-word grants cover a fixed displacement from the output pointer. -/
theorem output_vmem_offset_from_RAM {s : Machine} {base physical : Address} (offset : BitVec 12)
    (ram : OrdinaryWordWrite s (base + sign_extend (m := 64) offset) physical)
    (aligned : (base + sign_extend (m := 64) offset).toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some base) (word : Address) :
    (vmem_write (.Regidx 11#5) (sign_extend (m := 64) offset) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have read : (rX_bits (.Regidx 11#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 base pointer]
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-- Both aligned zero-fill stores follow from ordinary RAM grants. -/
theorem execute_clear_from_RAM {s : Machine} {base physical : Address} (offset : BitVec 12)
    (ram : OrdinaryWordWrite s (base + sign_extend (m := 64) offset) physical)
    (aligned : (base + sign_extend (m := 64) offset).toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some base) :
    (execute_STORE offset (.Regidx 0) (.Regidx 11) 8).run s =
      .ok (.Retire_Success ()) (patchWord s physical 0) := by
  exact execute_clear s _ offset (output_vmem_offset_from_RAM offset ram aligned pointer 0)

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
theorem output_byte_vmem_from_RAM {s : Machine} {base offset address physical : Address} {byte : BitVec 8}
    (ram : OrdinaryByteWrite s address physical)
    (pointer : s.regs.get? .x13 = some base) (effective : base + offset = address) :
    (vmem_write (.Regidx 13#5) offset 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchByte s physical byte) := by
  have read : (rX_bits (.Regidx 13#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 base pointer]
  have unmasked := ram.unmasked
  have writes := virtualByteWrite ram byte
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, effective, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-- Either loop byte store follows from ordinary RAM permission. -/
theorem execute_store_byte_from_RAM {s : Machine} {address physical word : Address} (src : regidx)
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x13 = some address)
    (read : (rX_bits src).run s = .ok word s) :
    (execute_STORE 0 src (.Regidx 13) 1).run s =
      .ok (.Retire_Success ()) (patchByte s physical (word.truncate 8)) := by
  apply execute_store_byte s _ src word read
  exact output_byte_vmem_from_RAM ram pointer (by simp)

theorem read_x10 (s : Machine) (value : BitVec 64) (known : s.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 value known]

theorem read_x12 (s : Machine) (value : BitVec 64) (known : s.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 value known]

end Libp2p.VarintPut.RISCV64
