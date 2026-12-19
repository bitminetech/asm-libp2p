import Proofs.GossipOutReadyRISCV64Flags
import Proofs.GSRpcRISCV64Shifts
import Models.CandidatesRISCV64Trace
import Proofs.FanoutListRISCV64BoardCells
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 80} {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)


open Sail.ConcurrencyInterfaceV1.PreSail
open KeepOutbound.RISCV64 (execute_slli2)

theorem cellAddr (list : Word) (i : Nat) :
    list + (word i <<< (2 : Nat)) = cell list i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact congrArg (list + ·) (indexOffset i)

theorem execute_slli52 (s after : Machine) (value : BitVec 64) (src dst : regidx)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value <<< (52 : Nat))).run s = .ok () after) :
    (execute_SHIFTIOP 52 src dst .SLLI).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (52 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) =
        value <<< (52 : Nat) := by rfl
  erw [bits, write]
  rfl

theorem execute_slli63 (s after : Machine) (value : BitVec 64) (src dst : regidx)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value <<< (63 : Nat))).run s = .ok () after) :
    (execute_SHIFTIOP 63 src dst .SLLI).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (63 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) =
        value <<< (63 : Nat) := by rfl
  erw [bits, write]
  rfl


def Frame (c : Call) (p : Mapping) (s t : Machine) (site : Fin 80) (i j : Nat) :=
  Live c p s t site ∧ t.regs.get? .x10 = some (peer c.table i) ∧
  t.regs.get? .x11 = some (entry c.column c.q i) ∧ t.regs.get? .x12 = some c.count ∧
  t.regs.get? .x13 = some c.list ∧ t.regs.get? .x14 = some (word i) ∧
  t.regs.get? .x15 = some (word j)

theorem inc (i : Nat) : word i + 1#64 = word (i+1) := (succWord i).symm

theorem peerNext (p : Word) (i : Nat) : peer p i + 184#64 = peer p (i+1) :=
  peer_next p i

theorem narrow {i : Nat} (h : i < 65536) : (BitVec.ofNat 32 i).setWidth 64 = word i := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : i < 2^32),
    Nat.mod_eq_of_lt (by omega : i < 2^64)]

end Libp2p.Candidates.RISCV64.OnBoard
