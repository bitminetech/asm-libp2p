import Proofs.ScoreDecayRISCV64Call
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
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


open SeenFind (AtByte)
variable {v w : Store} {m n : Machine}

theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value <<< 6)).run s = .ok () after) :
    (execute_SHIFTIOP 6 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (6 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = value <<< 6 := by rfl
  erw [bits]
  erw [write]
  rfl


def Progress (c : Call) (p : Mapping) (s : Machine) (k : Edge) :=
  k.ok c.q → ∀ t w, Inv c p s (k.src c.q) t w →
    ∃ u, Piece c p k w t u ∧ Inv c p s (k.dst c.q) u (k.update c.q decay w)

theorem previous {x n : Nat} (h : x < n) : word (n-x) + (4095#12).signExtend 64 = word (n-(x+1)) := by
  rw [← decrement h,BitVec.sub_eq_add_neg]
  rfl

end Libp2p.ScoreDecay.RISCV64
