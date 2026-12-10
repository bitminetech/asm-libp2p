import Proofs.ShellEntryRISCV64Decode
import Proofs.VarintLengthRISCV64

namespace Libp2p.ShellEntry.RISCV64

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

theorem execute_load (s : Machine) (offset : BitVec 12) (src dst : regidx)
    (word : BitVec 64) (after : Machine)
    (target : (wX_bits dst word).run s = .ok () after)
    (read : (vmem_read src (sign_extend (m := 64) offset) 8
      (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD offset src dst false 8).run s =
      .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  simp only [execute_LOAD, run_bind, asserted, read, extension, target, run_pure, RETIRE_SUCCESS]

theorem execute_store (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x14 = some word)
    (write : (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 14) (.Regidx 12) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 14)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem execute_shift_left (s : Machine) (a : BitVec 64) (known : s.regs.get? .x11 = some a) :
    (execute_SHIFTIOP 32 (.Regidx 11) (.Regidx 11) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x11 (a <<< 32)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem execute_shift_right (s : Machine) (a : BitVec 64) (known : s.regs.get? .x11 = some a) :
    (execute_SHIFTIOP 32 (.Regidx 11) (.Regidx 11) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x11 (a >>> 32)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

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
      .ok (.Retire_Success ()) (if y.toNat ≤ x.toNat then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : x.toNat < y.toNat <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, leftRead, rightRead,
      RETIRE_SUCCESS, take, Nat.le_of_not_gt, Nat.not_le.mpr, destination, branch, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.ule]

end Libp2p.ShellEntry.RISCV64
