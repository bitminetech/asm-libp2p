import Proofs.GSSendPartialRISCV64Byte
import Proofs.GSSendPartialRISCV64Control
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (7 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 7 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (7 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (7 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (3 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 3 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (3 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (3 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_ori (s after : Machine) (src dst : regidx) (imm : BitVec 12) (x : BitVec 64)
    (a : (rX_bits src).run s = .ok x s)
    (write : (wX_bits dst (x ||| sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ORI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, a, write, run_pure, RETIRE_SUCCESS]


end Libp2p.GSSendPartial.RISCV64
