import Proofs.TopicTidyRISCV64Decode
import Reference.TopicTidy
import Proofs.VarintLengthRISCV64
import Proofs.VarintLengthRISCV64RAM

namespace Libp2p.TopicTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

open Discv5.Baseline
open Libp2p.VarintLength.RISCV64 (OrdinaryWordWrite patchWord virtualWordWrite)
theorem wordStoreRAM {s : Machine} {address physical : Address} {ptr : regidx} (word : BitVec 64)
    (grant : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (known : (rX_bits ptr).run s = .ok address s) :
    (vmem_write ptr 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have source : (get_transformed_data_addr ptr 0#64 (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      known, BitVec.add_zero, grant.unmasked]
  have written := virtualWordWrite grant aligned word
  simp only [EStateM.run] at source written
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, written]

theorem execute_store_value (s after : Machine) (word : BitVec 64)
    (wordZero : word = 0)
    (write : (vmem_write (.Regidx 10) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 0) (.Regidx 10) 8).run s =
      .ok (.Retire_Success ()) after := by
  subst word
  have read : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb (0#64) ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = 0#64 := by
    change ((0#64).extractLsb' 0 64).setWidth 64 = 0#64
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

end Libp2p.TopicTidy.RISCV64
