import Proofs.HeapFreeRISCV64Scalar
import Proofs.HeapFreeRISCV64Branch
import Models.HeapFreeRISCV64Path
noncomputable section
namespace Libp2p.HeapFree.RISCV64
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



structure Fixed (c : Call) (k : Block) (t : Machine) : Prop where
  heap : t.regs.get? .x12 = some (c.state+word c.q.start)
  size : t.regs.get? .x14 = some (word k.size)
  cap : t.regs.get? .x15 = some (word c.q.capacity)
  order : t.regs.get? .x16 = some (word k.order)
  list : t.regs.get? .x17 = some (c.state+word (head k.order))
  mask : t.regs.get? .x11 = some flag
  nil : t.regs.get? .x30 = some nilLink

structure Loop (c : Call) (k : Block) (t : Machine) : Prop extends Fixed c k t where
  pos : t.regs.get? .x13 = some (word k.pos)

theorem plus (a : Word) (i j : Nat) : a + word i + word j = a + word (i+j) := by
  unfold word
  rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem movePos (x y : Nat) : word (x+y+16) - word x + sign_extend (m := 64) (-16#12) = word y := by
  have pos := position x y
  rw [BitVec.sub_eq_add_neg (x := word (x+y+16) - word x)] at pos
  exact pos

theorem blockSize {k : Block} (v : Valid c.q) (fit : k.InHeap c.q) :
    (1#64 <<< ((word k.order).toNat % 64)) = word k.size := by
  have := Nat.le_trans fit.2.1 v.upper
  rw [exactWord (by omega),Nat.mod_eq_of_lt (by omega)]
  exact width k.order


end Libp2p.HeapFree.RISCV64
