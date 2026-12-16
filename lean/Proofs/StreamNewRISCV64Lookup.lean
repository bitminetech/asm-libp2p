import Proofs.AllocSlotRISCV64Equal
import Proofs.StreamNewRISCV64Start
import Proofs.StreamNewRISCV64Changes
noncomputable section
namespace Libp2p.StreamNew.RISCV64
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




theorem sameClear (p : Mapping) (h : t.mem = u.mem) (a : Word) (n : Nat) :
    (AllocSlot.clear (storeWord p) a t n).mem = (AllocSlot.clear (storeWord p) a u n).mem := by
  induction n generalizing a t u with
  | zero => exact h
  | succ n ih => exact ih (storeEq h (a+8) 0 p) (a+8)

theorem sameReserve (c : Call) (p : Mapping) (h : t.mem = u.mem) :
    (reserve c p t).mem = (reserve c p u).mem := by
  unfold reserve AllocSlot.reference
  split
  · exact storeEq h _ _ p
  · exact storeEq (sameClear p (storeEq h _ _ p) _ _) _ _ p

theorem lookup (e : Boundary c p s) :
    ∃ x y, SegmentAt c s (initial c) x ∧ Entry c p x ∧ Lookup c x y ∧ Live c p s y 20 ∧
      y.mem = (checked c p s).mem ∧ y.regs.get? .x2 = some c.frame := by
  obtain ⟨x,pre,st,args,eq⟩ := start e
  have entry := e.lookupEntry x st args eq
  obtain ⟨y,run,sy,_,mem⟩ := AllocSlot.RISCV64.call entry
  have localStable : Stable p x y := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,sy.memory⟩
    intro i hi
    apply sy.registers
    cases i <;> first | rfl | contradiction
  have pc : y.regs.get? .PC = some (c.base+80) := by
    have ends {base stop : Address} {s t : Machine} {trace : List AllocSlot.RISCV64.Observation}
        (r : AllocSlot.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
      induction r with
      | done _ returned => exact returned
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have my : y.mem = (checked c p s).mem := mem.trans (sameReserve c p eq)
  exact ⟨x,y,pre,entry,run.serial,
    ⟨st.trans localStable,keepImage e ((ownedChange e (slotRest e)).same my) (fun _ g => g),pc⟩,
    my,(sy.registers .x2 rfl).trans args.2.2.1⟩

end Libp2p.StreamNew.RISCV64
