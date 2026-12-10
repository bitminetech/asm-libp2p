import Proofs.ShellRoomRISCV64Decode
import Proofs.ShellRoomReference
import Proofs.VarintLengthRISCV64

namespace Libp2p.ShellRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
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

theorem execute_store_value (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x5 = some word)
    (write : (vmem_write (.Regidx 11) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 5) (.Regidx 11) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 5)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

def borrow (x y : BitVec 64) : BitVec 64 := if x < y then 1 else 0

theorem masked_room (h : Header) :
    let remain := h.size - h.offset
    let mask := (borrow h.size h.offset ||| borrow remain h.count) + (-1 : BitVec 64)
    (remain - h.count) &&& mask = reference h := by
  dsimp only
  rw [← saturatingSub_twice]
  by_cases off : h.size < h.offset
  · by_cases count : h.size - h.offset < h.count
    all_goals
      simp only [borrow, saturatingSub, off, count, if_true, if_false]
      split
      · simp
      · rename_i no
        have bound : ¬ 0 < h.count.toNat := by
          intro positive
          apply no
          exact BitVec.lt_def.mpr positive
        have zero : h.count = 0#64 := BitVec.eq_of_toNat_eq (by change h.count.toNat = 0; omega)
        simp [zero]
  · by_cases count : h.size - h.offset < h.count
    · simp only [borrow, saturatingSub, off, count, if_true, if_false]
      exact BitVec.and_zero
    · simp only [borrow, saturatingSub, off, count, if_false]
      exact BitVec.and_allOnes

theorem execute_sub (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE right left dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

theorem execute_or (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x ||| y)).run s = .ok () after) :
    (execute_RTYPE right left dst .OR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

theorem execute_and (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x &&& y)).run s = .ok () after) :
    (execute_RTYPE right left dst .AND).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

theorem execute_sltu (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (borrow x y)).run s = .ok () after) :
    (execute_RTYPE right left dst .SLTU).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS]
  have same : zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y)) = borrow x y := by
    change zero_extend (m := 64) (bool_to_bit (Int.ofNat x.toNat <b Int.ofNat y.toNat)) = _
    unfold borrow
    by_cases small : x.toNat < y.toNat
    · have test : (Int.ofNat x.toNat <b Int.ofNat y.toNat) = true := by simp [small]
      rw [if_pos (BitVec.lt_def.mpr small), test]
      rfl
    · have test : (Int.ofNat x.toNat <b Int.ofNat y.toNat) = false := by simp [small]
      rw [if_neg (fun h => small (BitVec.lt_def.mp h)), test]
      rfl
  rw [same, write]

end Libp2p.ShellRoom.RISCV64
