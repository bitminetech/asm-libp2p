import Requirements.IdxDelRISCV64Equal
import Proofs.IdxDelRISCV64Verify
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




theorem storeOutside (e : Boundary c p s) (m : Machine) (a : Address)
    (away : ∀ x, c.owned x → a ≠ p.physical x) {i : Nat} (hi : i < c.q.slots) (v : Cell) :
    (storeCell p m (cell c.state i) v).mem[a.toNat]? = m.mem[a.toNat]? := by
  have ok : c.writable (cell c.state i) := ⟨i,hi,rfl⟩
  apply MuxRst.RISCV64.patchU32_outside
  intro k hk
  have ne := away _ (wordOwned e ok k hk)
  rw [e.contiguous _ ok k hk] at ne
  exact ne

theorem footprint (e : Boundary c p s) : Footprint c p s (result c p s) := by
  intro a away
  have repairOut (xs : List Entry) (i k : Nat) (m : Machine) (hk : k < c.q.slots) :
      (repair c.q (storeCell p) c.state i k m xs).mem[a.toNat]? = m.mem[a.toNat]? := by
    induction xs generalizing i k m with
    | nil => exact storeOutside e m a away hk _
    | cons x xs ih =>
      rw [repair]
      split
      · exact (ih (i+1) _ _ (pos_lt e.valid i)).trans (storeOutside e m a away hk _)
      · exact ih _ _ _ hk
  suffices run : ∀ xs i, (erase c.q (storeCell p) c.state i s xs).mem[a.toNat]? = s.mem[a.toNat]? from
    run c.q.entries 0
  intro xs
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    rw [erase]
    split
    · exact repairOut xs _ _ _ (pos_lt e.valid i)
    · exact ih _

end Libp2p.IdxDel.RISCV64
