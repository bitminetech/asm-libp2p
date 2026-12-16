import Proofs.ScoreDeliveryRISCV64Number
import Proofs.HeapFreeRISCV64Scalar
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open Sail.ConcurrencyInterfaceV1.PreSail

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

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
theorem execute_bge (s : Machine) (pc x y : BitVec 64) (left right : regidx)
    (disp : BitVec 13) (target : BitVec 64) (atPC : s.regs.get? .PC = some pc)
    (readX : (rX_bits left).run s = .ok x s) (readY : (rX_bits right).run s = .ok y s)
    (destination : pc + sign_extend (m := 64) disp = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE disp right left .BGE).run s =
      .ok (.Retire_Success ()) (if y.toInt ≤ x.toInt then put s .nextPC target else s) := by
  have branch := permit_jump s target aligned compressed
  by_cases take : y.toInt ≤ x.toInt <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, readX, readY,
      RETIRE_SUCCESS, take, destination, branch, zopz0zKzJ_s, BitVec.sle,ge_iff_le]

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (1 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 1 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (1 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (1 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem execute_slli (s after : Machine) (src dst : regidx) (amount : BitVec 6) (value : BitVec 64)
    (supported : amount = 1#6 ∨ amount = 12#6 ∨ amount = 51#6 ∨ amount = 53#6)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb amount (Int.ofNat Functions.log2_xlen - 1).toNat 0) = value <<< amount.toNat := by
    rcases supported with rfl | rfl | rfl | rfl <;> rfl
  erw [bits]
  erw [write]
  rfl


theorem jump59 (e : Boundary c p s) (l : Live c p s t 59) :
    Edge c 59 t (redirect c.base 59 68 t) ∧ Live c p s (redirect c.base 59 68 t) 68 := by
  let a := prepared c.base 59 t
  let next := sequentialTarget c.base 59
  have pc : a.regs.get? .PC = some (sitePC c.base 59) := (prepare_read (by decide)).trans l.pc
  have nr : (get_next_pc ()).run a = .ok next a := run_read a .nextPC next (read_put _ _ _)
  have zw (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have dest : sitePC c.base 59 + sign_extend (m := 64) (36#21) = sitePC c.base 68 := by
    change c.base + 236#64 + (36#21).signExtend 64 = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 68) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide)
  have zca := (e.profile a (l.stable.put .nextPC _ rfl)).1
  have eff : (execute_JAL (36#21) (.Regidx 0)).run a =
      .ok (.Retire_Success ()) (put a .nextPC (sitePC c.base 68)) := by
    simp only [execute_JAL, run_bind, run_pure, nr, run_read a .PC _ pc,
      dest, permit_jump a _ even zca, zw]
  exact l.taken e eff

theorem jump75 (e : Boundary c p s) (l : Live c p s t 75) :
    Edge c 75 t (redirect c.base 75 38 t) ∧ Live c p s (redirect c.base 75 38 t) 38 := by
  let a := prepared c.base 75 t
  let next := sequentialTarget c.base 75
  have pc : a.regs.get? .PC = some (sitePC c.base 75) := (prepare_read (by decide)).trans l.pc
  have nr : (get_next_pc ()).run a = .ok next a := run_read a .nextPC next (read_put _ _ _)
  have zw (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have dest : sitePC c.base 75 + sign_extend (m := 64) (-148#21) = sitePC c.base 38 := by
    change c.base + 300#64 + (-148#21).signExtend 64 = c.base + 152#64
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 38) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide)
  have zca := (e.profile a (l.stable.put .nextPC _ rfl)).1
  have eff : (execute_JAL (-148#21) (.Regidx 0)).run a =
      .ok (.Retire_Success ()) (put a .nextPC (sitePC c.base 38)) := by
    simp only [execute_JAL, run_bind, run_pure, nr, run_read a .PC _ pc,
      dest, permit_jump a _ even zca, zw]
  exact l.taken e eff

theorem test48 (e : Boundary c p s) (l : Live c p s t 48) {x : Word}
    (left : t.regs.get? .x15 = some (0xffe0000000000000#64))
    (right : t.regs.get? .x16 = some (x <<< (1 : Nat))) :
    let a := prepared c.base 48 t
    (executeScalar (siteAt 48).scalar).run a = .ok (.Retire_Success ())
      (if nan x = true then put a .nextPC (sitePC c.base 60) else a) := by
  let a := prepared c.base 48 t
  have cur : a.regs.get? .PC = some (sitePC c.base 48) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (48#13) = sitePC c.base 60 := by
    change c.base + 192#64 + 48#64 = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have zca := (e.profile a (l.stable.put .nextPC _ rfl)).1
  have run := QEvent.RISCV64.execute_bltu a _ (0xffe0000000000000#64) (x <<< (1 : Nat)) (.Regidx 15) (.Regidx 16)
    _ _ cur (reg15 _ _ ((prepare_read (by decide)).trans left)) (reg16 _ _ ((prepare_read (by decide)).trans right)) dest even zca
  simp only [shiftTest] at run
  exact run

theorem test50 (e : Boundary c p s) (l : Live c p s t 50) {x : Word}
    (left : t.regs.get? .x15 = some (0xffe0000000000000#64))
    (right : t.regs.get? .x16 = some (x <<< (1 : Nat))) :
    let a := prepared c.base 50 t
    (executeScalar (siteAt 50).scalar).run a = .ok (.Retire_Success ())
      (if nan x = true then put a .nextPC (sitePC c.base 68) else a) := by
  let a := prepared c.base 50 t
  have cur : a.regs.get? .PC = some (sitePC c.base 50) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 50 + sign_extend (m := 64) (72#13) = sitePC c.base 68 := by
    change c.base + 200#64 + 72#64 = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 68) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide)
  have zca := (e.profile a (l.stable.put .nextPC _ rfl)).1
  have run := QEvent.RISCV64.execute_bltu a _ (0xffe0000000000000#64) (x <<< (1 : Nat)) (.Regidx 15) (.Regidx 16)
    _ _ cur (reg15 _ _ ((prepare_read (by decide)).trans left)) (reg16 _ _ ((prepare_read (by decide)).trans right)) dest even zca
  simp only [shiftTest] at run
  exact run

theorem test57 (e : Boundary c p s) (l : Live c p s t 57) {x y : Word}
    (left : t.regs.get? .x15 = some (key x))
    (right : t.regs.get? .x16 = some (key y)) :
    let a := prepared c.base 57 t
    (executeScalar (siteAt 57).scalar).run a = .ok (.Retire_Success ())
      (if less x y = false then put a .nextPC (sitePC c.base 68) else a) := by
  let a := prepared c.base 57 t
  have cur : a.regs.get? .PC = some (sitePC c.base 57) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 57 + sign_extend (m := 64) (44#13) = sitePC c.base 68 := by
    change c.base + 228#64 + 44#64 = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 68) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide)
  have zca := (e.profile a (l.stable.put .nextPC _ rfl)).1
  have run := execute_bge a _ (key x) (key y) (.Regidx 15) (.Regidx 16)
    _ _ cur (reg15 _ _ ((prepare_read (by decide)).trans left)) (reg16 _ _ ((prepare_read (by decide)).trans right)) dest even zca
  simp only [keyCmp] at run
  exact run

theorem test61 (e : Boundary c p s) (l : Live c p s t 61) {x : Word}
    (left : t.regs.get? .x15 = some (x <<< (12 : Nat)))
    (n : nan x = true) :
    let a := prepared c.base 61 t
    (executeScalar (siteAt 61).scalar).run a = .ok (.Retire_Success ())
      (if signaling x = false then put a .nextPC (sitePC c.base 64) else a) := by
  let a := prepared c.base 61 t
  have cur : a.regs.get? .PC = some (sitePC c.base 61) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 61 + sign_extend (m := 64) (12#13) = sitePC c.base 64 := by
    change c.base + 244#64 + 12#64 = c.base + 256#64
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 64) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 256 (by decide)
  have zca := (e.profile a (l.stable.put .nextPC _ rfl)).1
  have run := BehaviourPenalty.RISCV64.execute_blt a _ (x <<< (12 : Nat)) (0#64) (.Regidx 15) (.Regidx 0)
    _ _ cur (reg15 _ _ ((prepare_read (by decide)).trans left)) rfl dest even zca
  simp only [quietTest _ n] at run
  exact run

end Libp2p.ScoreDelivery.RISCV64
