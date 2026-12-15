import Proofs.ShellLayoutRISCV64Steps
import Proofs.HeapFreeRISCV64Scalar
import Proofs.RoomRISCV64Steps
import Proofs.ShellSizeRISCV64Steps
import Proofs.ObservedRISCV64
import Proofs.IdxAddRISCV64Scalar
import Proofs.IdxDelReference
import Proofs.IdxDelRISCV64Control
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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




structure Frame (c : Call) (p : Mapping) (s t : Machine) (i : Fin 71)
    (h : Word) (j : Option Word) : Prop where
  live : Live c p s t i
  idx : t.regs.get? .x10 = some c.state
  table : t.regs.get? .x12 = some c.table
  slots : t.regs.get? .x13 = some (word c.q.slots)
  target : t.regs.get? .x14 = some (word c.q.target.index)
  stride : t.regs.get? .x15 = some (word c.q.stride)
  hole : t.regs.get? .x16 = some h
  cur : t.regs.get? .x17 = j

def HashStart (c : Call) (p : Mapping) (s t : Machine) (h : Word) (j : Option Word) (x : Entry) :=
  Frame c p s t 5 h j ∧ t.regs.get? .x5 = some (word x.index)

def Mixing (c : Call) (p : Mapping) (s t : Machine) (h : Word) (j : Option Word)
    (x : Entry) (ptr acc : Word) (n : Nat) :=
  Frame c p s t 20 h j ∧ t.regs.get? .x5 = some (word x.index) ∧
  t.regs.get? .x6 = some ptr ∧ t.regs.get? .x7 = some (word n) ∧
  t.regs.get? .x28 = some acc ∧ t.regs.get? .x29 = some Hash.prime

def Reducing (c : Call) (p : Mapping) (s t : Machine) (h : Word) (j : Option Word)
    (x : Entry) (acc : Word) (rem n : Nat) :=
  Frame c p s t (if n = 0 then 39 else 29) h j ∧ t.regs.get? .x5 = some (word x.index) ∧
  t.regs.get? .x6 = some (word rem) ∧ t.regs.get? .x7 = some (word n) ∧ t.regs.get? .x28 = some acc

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl


theorem execute_slli13 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (13 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 13 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (13 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (13 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem execute_slli14 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (14 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 14 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (14 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (14 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem execute_slli40 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (40 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 40 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (40 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (40 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

end Libp2p.IdxDel.RISCV64
