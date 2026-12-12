import Proofs.QStreamOfRISCV64Fetch
import Reference.QStreamOf


namespace Libp2p.QStreamOf.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem execute_load (s : Machine) (disp : BitVec 12) (src dst : regidx)
    (word : BitVec 64) (after : Machine)
    (target : (wX_bits dst word).run s = .ok () after)
    (read : (vmem_read src (sign_extend (m := 64) disp) 8
      (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD disp src dst false 8).run s =
      .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  simp only [execute_LOAD, run_bind, asserted, read, extension, target, run_pure, RETIRE_SUCCESS]

theorem execute_store_value (s after : Machine) (word : BitVec 64) (src dst : regidx) (disp : BitVec 12)
    (known : (rX_bits src).run s = .ok word s)
    (write : (vmem_write dst (sign_extend (m := 64) disp) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE disp src dst 8).run s =
      .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, known]
  erw [low, write]
  rfl

theorem shift_right (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x >>> amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_right x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x >>> amount.toNat := by
    change x >>> (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

theorem shift_left (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_left x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x <<< amount.toNat := by
    change x <<< (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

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

private theorem permit_jump (s : Machine) (target : BitVec 64)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

set_option linter.unusedSimpArgs false in
theorem execute_bgeu (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits left).run s = .ok x s)
    (rightRead : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BGEU).run s =
      .ok (.Retire_Success ()) (if x.toNat < y.toNat then s else put s .nextPC target) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : x.toNat < y.toNat
  all_goals have taken : y.toNat ≤ x.toNat ↔ ¬ x.toNat < y.toNat := by omega
  all_goals simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, destination, branch, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ult, BitVec.ule, taken]

theorem narrowByShift (x : BitVec 64) :
    ((x <<< (32 : Nat)) >>> (32 : Nat)) = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases inside : i < 32
  · simp [inside, show 32 + i < 64 by omega, show 32 + i - 32 = i by omega, bound]
  · simp [inside, show ¬ 32 + i < 64 by omega, bound]

theorem execute_beq (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (leftRead : (rX_bits left).run s = .ok x s)
    (rightRead : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BEQ).run s =
      .ok (.Retire_Success ()) (if x = y then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases same : x = y <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, same, destination, branch, beq_iff_eq]

end Libp2p.QStreamOf.RISCV64
