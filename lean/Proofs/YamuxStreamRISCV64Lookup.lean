import Proofs.MuxFindRISCV64Equal
import Proofs.YamuxStreamRISCV64Start
import Proofs.YamuxStreamRISCV64Reads
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


theorem firstFind (e : Boundary c p s) {x : Machine} (st : Stable p s x)
    (args : Args c x (c.base-848) (c.base+64) c.state (c.frame+40) c.actions)
    (eq : x.mem = (preparedQuery c p s).mem) (entry : FindEntry c p x 64 c.q.side) :
    ∃ y, Piece c p x y (.find 64 c.q.side) ∧ Live c p s y 16 ∧
      y.mem = (found c p s).mem ∧ y.regs.get? .x2 = some c.frame := by
  obtain ⟨y,run,sy,_,mem⟩ := MuxFind.RISCV64.call entry
  have localStable : Stable p x y := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,sy.memory⟩
    intro i hi
    apply sy.registers
    cases i <;> first | rfl | contradiction
  have pc : y.regs.get? .PC = some (c.base+64) := by
    have ends {base stop : Address} {s t : Machine} {trace : List MuxFind.RISCV64.Observation}
        (r : MuxFind.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
      induction r with
      | done _ returned => exact returned
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have my : y.mem = (found c p s).mem := mem.trans (storeEq eq c.actions (lookup c.q c.q.side) p)
  exact ⟨y,⟨entry,run.serial⟩,
    ⟨st.trans localStable,keepImage e ((ownedChange e (foundRest e)).same my) (fun _ g => g),pc⟩,
    my,(sy.registers .x2 rfl).trans args.2.2.1⟩


def second (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (switched c p s) c.actions (lookup c.q 0)
theorem secondRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (second c p s) :=
  outputChange e (switchRest e) _

theorem otherFind (e : Boundary c p s) {x : Machine} (st : Stable p s x)
    (args : Args c x (c.base-848) (c.base+100) c.state (c.frame+40) c.actions)
    (eq : x.mem = (switched c p s).mem) (entry : FindEntry c p x 100 0) :
    ∃ y, Piece c p x y (.find 100 0) ∧ Live c p s y 25 ∧
      y.mem = (second c p s).mem ∧ y.regs.get? .x2 = some c.frame := by
  obtain ⟨y,run,sy,_,mem⟩ := MuxFind.RISCV64.call entry
  have localStable : Stable p x y := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,sy.memory⟩
    intro i hi
    apply sy.registers
    cases i <;> first | rfl | contradiction
  have pc : y.regs.get? .PC = some (c.base+100) := by
    have ends {base stop : Address} {s t : Machine} {trace : List MuxFind.RISCV64.Observation}
        (r : MuxFind.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
      induction r with
      | done _ returned => exact returned
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have my : y.mem = (second c p s).mem := mem.trans (storeEq eq c.actions (lookup c.q 0) p)
  exact ⟨y,⟨entry,run.serial⟩,
    ⟨st.trans localStable,keepImage e ((ownedChange e (secondRest e)).same my) (fun _ g => g),pc⟩,
    my,(sy.registers .x2 rfl).trans args.2.2.1⟩


end Libp2p.YamuxStream.RISCV64
