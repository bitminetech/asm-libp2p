import Models.SortScoreRISCV64Trace
import Proofs.SortScoreRISCV64Cells
noncomputable section
namespace Libp2p.SortScore.RISCV64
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

variable {i j : Fin 66} {xs : List Peer} {k l : Nat} {v : Peer}
open MuxRst.RISCV64 (patchU32 patchU32_outside)


open Sail.ConcurrencyInterfaceV1.PreSail
open KeepOutbound.RISCV64 (execute_slli2)

theorem cellAddr (list : Word) (i : Nat) :
    list + (word i <<< (2 : Nat)) = cell list i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact congrArg (list + ·) (indexOffset i)

theorem previous (j : Nat) : word (j+1) + sign_extend (m:=64) (4095#12) = word j := by
  rw [succWord]
  rw [BitVec.add_assoc,show (1 : Word) + sign_extend (m:=64) (4095#12) = 0#64 by decide,BitVec.add_zero]

theorem scoreAligned (e : Boundary c p s) (x : Peer) :
    (field c.table x).toNat % 8 = 0 := by
  apply aligned_offset _ _ e.tableAligned
  unfold PeerAt.peerStride
  omega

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


def Common (c : Call) (p : Mapping) (s t : Machine) (site : Fin 66) (i : Nat) :=
  Live c p s t site ∧ t.regs.get? .x10 = some c.list ∧
  t.regs.get? .x11 = some (word c.q.input.length) ∧ t.regs.get? .x12 = some c.table ∧
  t.regs.get? .x13 = some (word i)

def Carry (c : Call) (t : Machine) (j : Nat) (x : Peer) :=
  t.regs.get? .x14 = some (word j) ∧ t.regs.get? .x15 = some (x.setWidth 64) ∧
  t.regs.get? .x16 = some (key (-1) (c.q.score x))

def AtPhase (c : Call) (p : Mapping) (s t : Machine) : Phase → Prop
  | .outer i => Common c p s t 2 i
  | .inner i j x => Common c p s t 27 i ∧ Carry c t j x
  | .place i j x => Common c p s t 59 i ∧ Carry c t j x

def AtNew (c : Call) (p : Mapping) (s t : Machine) (i : Nat) (x : Peer) :=
  Common c p s t 10 i ∧ t.regs.get? .x15 = some (x.setWidth 64) ∧
  t.regs.get? .x16 = some (c.q.score x)

def AtOld (c : Call) (p : Mapping) (s t : Machine) (site : Fin 66)
    (i j : Nat) (x : Peer) (v : Word) :=
  Common c p s t site i ∧ Carry c t (j+1) x ∧ t.regs.get? .x5 = some (cell c.list j) ∧
  t.regs.get? .x7 = some (word j) ∧ t.regs.get? .x17 = some v

end Libp2p.SortScore.RISCV64
