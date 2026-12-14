import Proofs.GsProposalRISCV64Fetch
import Proofs.ShellSizeRISCV64RAM

noncomputable section
namespace Libp2p.GsProposal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open QEvent.RISCV64 (Machine)
open Libp2p.ShellSize.RISCV64 (execute_addi execute_add)

abbrev put := Discv5.RISCV64.LinuxRAM.put

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

private theorem shift_left (s : Machine) (src dst : regidx) (amount : BitVec 6) (x : BitVec 64)
    (read : (rX_bits src).run s = .ok x s) (after : Machine)
    (write : (wX_bits dst (x <<< amount.toNat)).run s = .ok () after) :
    (execute_SHIFTIOP amount src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure, RETIRE_SUCCESS]
  have value : Sail.shift_bits_left x (Sail.BitVec.extractLsb amount ((Int.ofNat LeanRV64D.Functions.log2_xlen - 1).toNat) 0) =
      x <<< amount.toNat := by
    change x <<< (amount.extractLsb' 0 6).toNat = _
    rw [BitVec.extractLsb'_eq_self]
  erw [value, write]

private theorem sltu (s : Machine) (left right dest : regidx) (x y : BitVec 64)
    (readLeft : (rX_bits left).run s = .ok x s)
    (readRight : (rX_bits right).run s = .ok y s)
    (after : Machine)
    (write : (wX_bits dest (if x.toNat < y.toNat then 1 else 0)).run s = .ok () after) :
    (execute_RTYPE right left dest .SLTU).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readLeft, readRight, run_pure, RETIRE_SUCCESS]
  have bit : zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y)) =
      (if x.toNat < y.toNat then 1 else 0) := by
    have compare : zopz0zI_u x y = decide (x.toNat < y.toNat) := by
      change decide (Int.ofNat x.toNat < Int.ofNat y.toNat) = _
      by_cases h : x.toNat < y.toNat
      · have yes : decide (Int.ofNat x.toNat < Int.ofNat y.toNat) = true :=
          decide_eq_true (Int.ofNat_lt.mpr h)
        exact yes.trans (decide_eq_true h).symm
      · have no : decide (Int.ofNat x.toNat < Int.ofNat y.toNat) = false :=
          decide_eq_false (fun lt => h (Int.ofNat_lt.mp lt))
        exact no.trans (decide_eq_false h).symm
    rw [compare]
    by_cases less : x.toNat < y.toNat <;>
      simp only [less, decide_true, decide_false, if_true, if_false] <;> rfl
  rw [bit, write]

theorem scalar_3 (s : Machine) (x y : Word)
    (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    (execute (siteAt 3).scalar).run s = .ok (.Retire_Success ()) (put s .x5 (x + y)) := by
  apply execute_add (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 x left]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 y right]
  · rfl

theorem scalar_11 (s : Machine) (x y : Word)
    (left : s.regs.get? .x6 = some x) (right : s.regs.get? .x5 = some y) :
    (execute (siteAt 11).scalar).run s = .ok (.Retire_Success ()) (put s .x6 (x + y)) := by
  apply execute_add (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x left]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 y right]
  · rfl

theorem scalar_4 (s : Machine) (x y : Word)
    (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x7 = some y) :
    (execute (siteAt 4).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 (if x.toNat < y.toNat then 1 else 0)) := by
  apply sltu (x := x) (y := y)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 x left]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 y right]
  · rfl

theorem scalar_5 (s : Machine) (x : Word) (known : s.regs.get? .x6 = some x) :
    (execute (siteAt 5).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 (x + (-1 : Word))) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x known]
  · rfl

theorem scalar_10 (s : Machine) (x : Word) (known : s.regs.get? .x6 = some x) :
    (execute (siteAt 10).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 (x + 34)) := by
  apply execute_addi (value := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x known]
  · rfl

theorem scalar_6 (s : Machine) (x y : Word)
    (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x7 = some y) :
    (execute (siteAt 6).scalar).run s = .ok (.Retire_Success ()) (put s .x5 (x - y)) := by
  change (execute_RTYPE (.Regidx 7) (.Regidx 5) (.Regidx 5) .SUB).run s = _
  have readL : (rX_bits (.Regidx 5)).run s = .ok x s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 x left]
  have readR : (rX_bits (.Regidx 7)).run s = .ok y s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 y right]
  simp only [execute_RTYPE, run_bind, readL, readR, run_pure, RETIRE_SUCCESS]
  rfl

theorem scalar_7 (s : Machine) (x y : Word)
    (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    (execute (siteAt 7).scalar).run s = .ok (.Retire_Success ()) (put s .x5 (x &&& y)) := by
  change (execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 5) .AND).run s = _
  have readL : (rX_bits (.Regidx 5)).run s = .ok x s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 x left]
  have readR : (rX_bits (.Regidx 6)).run s = .ok y s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 y right]
  simp only [execute_RTYPE, run_bind, readL, readR, run_pure, RETIRE_SUCCESS]
  rfl

theorem scalar_8 (s : Machine) (x : Word) (known : s.regs.get? .x5 = some x) :
    (execute (siteAt 8).scalar).run s =
      .ok (.Retire_Success ()) (put s .x5 (x <<< (4 : Nat))) := by
  apply shift_left (x := x)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 x known]
  · rfl

theorem scalar_9 (s : Machine) (pc : Word) (known : s.regs.get? .PC = some pc) :
    (execute (siteAt 9).scalar).run s =
      .ok (.Retire_Success ()) (put s .x6 pc) := by
  change (execute_UTYPE 0 (.Regidx 6) .AUIPC).run s = _
  have lookup : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc known
  simp only [execute_UTYPE, run_bind, lookup, run_pure, RETIRE_SUCCESS]
  change (match (wX_bits (.Regidx 6) (pc + 0#64)).run s with
    | .ok _ final => EStateM.Result.ok (ExecutionResult.Retire_Success ()) final
    | .error err final => EStateM.Result.error err final) = _
  rw [BitVec.add_zero]
  rfl

theorem scalar_16 (s : Machine) :
    (execute (siteAt 16).scalar).run s = .ok (.Retire_Success ()) (put s .x10 0) := by
  apply execute_addi (value := 0#64)
  · rfl
  · rfl

theorem clamped (a b i : Word) (valid : Valid a b) :
    ((a + b - i) &&& ((if (a + b).toNat < i.toNat then 1 else 0) + (-1 : Word))) =
      BitVec.ofNat 64 (row (select a b i)) := by
  rw [← saturation valid]
  by_cases h : (a + b).toNat < i.toNat
  · have outside : ¬ i ≤ a + b := by change ¬ i.toNat ≤ (a + b).toNat; omega
    rw [if_pos h, if_neg outside]
    simp
  · have within : i ≤ a + b := by change i.toNat ≤ (a + b).toNat; omega
    rw [if_neg h, if_pos within]
    have mask : (0 : Word) + (-1 : Word) = BitVec.allOnes 64 := by decide +kernel
    rw [mask]
    exact BitVec.and_allOnes

end Libp2p.GsProposal.RISCV64
