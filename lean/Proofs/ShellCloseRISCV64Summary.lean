import Requirements.ShellCloseRISCV64Equal
import Proofs.ShellCloseRISCV64Enter
import Proofs.ShellCloseRISCV64Switch
import Proofs.ShellCloseRISCV64Done
import Proofs.ShellCloseRISCV64Leave
import Proofs.ShellCloseRISCV64Walk
namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem itineraryInfo (b : Word) (q : Args) (d : Word) (ds : List Word) (a : Word) :
    (itinerary b d ds a).map Cycle.fd = ds ∧ cost b q (itinerary b d ds a) ≤ 26 * ds.length := by
  induction ds generalizing a with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons x xs ih =>
    obtain ⟨slots,bound⟩ := ih (advance a d (xs.length+1))
    have scan : (examine b d a (xs.length+1)).length ≤ 9 := by
      unfold examine
      split
      · split <;> exact of_decide_eq_true rfl
      · exact of_decide_eq_true rfl
    rw [itinerary,List.map_cons,cost,List.length_cons]
    refine ⟨congrArg (List.cons x) slots,?_⟩
    simp only [checkTrace,tickTrace,sendTrace,reloadTrace,List.length_cons,List.length_nil]
    split <;> omega

theorem ordered (b : Boundary p s base state stop) : Order p s base state := by
  have fixed := (itineraryInfo base state 0 (fixedSlots p s state) (state.ctx+40)).1
  have dynamic := (itineraryInfo base state state.stride (dynamicSlots p s state) (state.ctx+state.entries)).1
  unfold Order calls fixedPlan dynamicPlan
  rw [List.map_append,fixed,dynamic]
  exact ⟨rfl,b.unique⟩

theorem bounded (b : Boundary p s base state stop) : steps p s base state ≤ 1705000 := by
  have fixed := (itineraryInfo base state 0 (fixedSlots p s state) (state.ctx+40)).2
  have dynamic := (itineraryInfo base state state.stride (dynamicSlots p s state) (state.ctx+state.entries)).2
  have f : (fixedSlots p s state).length = 24 := sizeOfSlots _ _ _ _
  have g : (dynamicSlots p s state).length = state.capacity := sizeOfSlots _ _ _ _
  rw [f] at fixed
  rw [g] at dynamic
  have lim := b.count.2
  simp only [steps,fixedPlan,dynamicPlan,enterTrace,switchTrace,doneTrace,leaveTrace,
    List.length_cons,List.length_nil]
  omega

end Libp2p.ShellClose.RISCV64
