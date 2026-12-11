import Proofs.PBSizeRISCV64RAM

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (DecodeProfile execute_back execute_return patchWord)

theorem execute_store (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x5 = some word)
    (write : (vmem_write (.Regidx 12) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 5) (.Regidx 12) 8).run s =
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

theorem execute_left (s : Machine) (word : BitVec 64) (known : s.regs.get? .x5 = some word) :
    (execute_SHIFTIOP 3 (.Regidx 5) (.Regidx 5) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x5 (word <<< 3)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 word known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem execute_wire (s : Machine) (word : BitVec 64) (known : s.regs.get? .x5 = some word) :
    (execute_ITYPE 2 (.Regidx 5) (.Regidx 5) .ORI).run s =
      .ok (.Retire_Success ()) (put s .x5 (word ||| 2)) := by
  have read : (rX_bits (.Regidx 5)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 word known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

theorem execute_copy (s : Machine) (word : BitVec 64) (known : s.regs.get? .x6 = some word) :
    (execute_RTYPE (.Regidx 6) (.Regidx 0) (.Regidx 7) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x7 word) := by
  have read : (rX_bits (.Regidx 6)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 word known]
  apply Libp2p.ShellSize.RISCV64.execute_add (x := 0#64) (y := word)
  · rfl
  · exact read
  · simp only [BitVec.zero_add]
    rfl

theorem execute_count (s : Machine) (word : BitVec 64) (known : s.regs.get? .x28 = some word) :
    (execute_ITYPE 1 (.Regidx 28) (.Regidx 28) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x28 (word + 1#64)) := by
  have read : (rX_bits (.Regidx 28)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 word known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

def cursorIndex (first : Bool) : regidx := if first then .Regidx 5 else .Regidx 7

def cursorReg (first : Bool) : Register := if first then .x5 else .x7

def cursorWord (s : Machine) (first : Bool) : Option (BitVec 64) :=
  if first then s.regs.get? .x5 else s.regs.get? .x7

def setCursor (s : Machine) (first : Bool) (word : BitVec 64) : Machine :=
  if first then put s .x5 word else put s .x7 word

theorem cursorWord_congr {s t : Machine} (first : Bool) (h : s.regs = t.regs) :
    cursorWord s first = cursorWord t first := by simp only [cursorWord, h]

theorem execute_reduce (s : Machine) (first : Bool) (word : BitVec 64)
    (known : cursorWord s first = some word) :
    (execute_SHIFTIOP 7 (cursorIndex first) (cursorIndex first) .SRLI).run s =
      .ok (.Retire_Success ()) (setCursor s first (word >>> 7)) := by
  cases first
  · have read : (rX_bits (.Regidx 7)).run s = .ok word s := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 word known]
    simp only [cursorIndex, setCursor, Bool.false_eq_true, if_false, execute_SHIFTIOP, run_bind, read, run_pure]
    rfl
  · exact Libp2p.VarintLength.RISCV64.execute_shift s word known

theorem execute_sum (s : Machine) (len count : BitVec 64)
    (atLen : s.regs.get? .x6 = some len) (atCount : s.regs.get? .x28 = some count) :
    (execute_RTYPE (.Regidx 28) (.Regidx 6) (.Regidx 5) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x5 (len + count)) := by
  apply Libp2p.ShellSize.RISCV64.execute_add (x := len) (y := count)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 len atLen]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 count atCount]
  · rfl

theorem execute_loop_test (s : Machine) (first : Bool) (pc word : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (atWord : cursorWord s first = some word)
    (atThreshold : s.regs.get? .x29 = some 128#64)
    (aligned : Sail.BitVec.access (pc + 12#64) 0 = 0#1) (profile : DecodeProfile s) :
    (execute_BTYPE 12 (.Regidx 29) (cursorIndex first) .BLTU).run s =
      .ok (.Retire_Success ()) (if word.toNat < 128 then put s .nextPC (pc + 12#64) else s) := by
  apply Libp2p.ShellSize.RISCV64.execute_bltu _ pc word 128 _ _ 12 _ atPC
  · cases first
    · simpa [cursorIndex, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using (run_read s .x7 word atWord)
    · simpa [cursorIndex, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using (run_read s .x5 word atWord)
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 128#64 atThreshold]
  · rfl
  · exact aligned
  · exact profile.compressed

theorem execute_overflow_test (s : Machine) (pc sum len : BitVec 64)
    (atPC : s.regs.get? .PC = some pc) (atSum : s.regs.get? .x5 = some sum)
    (atLen : s.regs.get? .x6 = some len)
    (aligned : Sail.BitVec.access (pc + 12#64) 0 = 0#1) (profile : DecodeProfile s) :
    (execute_BTYPE 12 (.Regidx 6) (.Regidx 5) .BLTU).run s =
      .ok (.Retire_Success ()) (if sum.toNat < len.toNat then put s .nextPC (pc + 12#64) else s) := by
  apply Libp2p.ShellSize.RISCV64.execute_bltu _ pc sum len _ _ 12 _ atPC
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 sum atSum]
  · simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 len atLen]
  · rfl
  · exact aligned
  · exact profile.compressed

end Libp2p.PBSize.RISCV64
