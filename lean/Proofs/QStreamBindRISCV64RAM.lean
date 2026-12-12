import Proofs.VarintPutRISCV64RAM
import Models.QStreamBindRISCV64RAM

namespace Libp2p.QStreamBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5500000
set_option maxRecDepth 10000

theorem store_u32_aligned (address : Address) (aligned : address.toNat % 4 = 0) :
    is_aligned_vaddr (.Virtaddr address) 4 = true := by
  change (Int.tmod (Int.ofNat address.toNat) 4 == 0) = true
  have remainder : (Int.ofNat address.toNat).tmod 4 = Int.ofNat (address.toNat % 4) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 4)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder, aligned]
  rfl

set_option cbv.warning false in
theorem store_u32_single_page (s : Machine) (address : Address) (aligned : address.toNat % 4 = 0) :
    (split_on_page_boundary address 4).run s = .ok (4, 0) s := by
  have low : address &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2^2 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have index : Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(4 : Nat) : Int)) 1 = address + 3#64 := by
    change address + 4#64 - 1#64 = address + 3#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have same : address &&& 0xfffffffffffff000#64 = (address + 3#64) &&& 0xfffffffffffff000#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ low, BitVec.and_or_distrib_right]
    change address &&& 0xfffffffffffff000#64 =
      address &&& 0xfffffffffffff000#64 ||| 0#64
    rw [BitVec.or_zero]
  have adjacent : (address &&& 0xfffffffffffff000#64 ==
      (address + 3#64) &&& 0xfffffffffffff000#64) = true := by
    rw [← same]
    simp
  unfold split_on_page_boundary
  dsimp only
  split
  · rfl
  · rename_i different
    apply False.elim
    apply different
    have result : (address &&& 0xfffffffffffff000#64 ==
      (Sail.BitVec.subInt (Sail.BitVec.addInt address (↑(4 : Nat) : Int)) 1) &&& 0xfffffffffffff000#64) = true := by
      rw [index]
      exact adjacent
    conv =>
      lhs
      arg 1
      arg 2
      cbv
    conv =>
      lhs
      arg 2
      arg 2
      cbv
    exact result

theorem virtualU32Write {s : Machine} {address physical : Address}
    (ram : OrdinaryU32Write s address physical) (aligned : address.toNat % 4 = 0) (word : BitVec 32) :
    (vmem_write_addr (.Virtaddr address) 4 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchU32 s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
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

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_store_U32 (s after : Machine) (word : BitVec 64) (src dst : regidx)
    (known : (rX_bits src).run s = .ok word s)
    (write : (vmem_write dst 0#64 4 (word.setWidth 32) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) : (execute_STORE 0 src dst 4).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (4 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 4) =
      word.setWidth 32 := by rfl
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low]
  have disp : sign_extend (m := 64) (0#12) = 0#64 := rfl
  erw [disp, write]
  rfl

end Libp2p.QStreamBind.RISCV64
