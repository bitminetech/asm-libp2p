import Requirements.ShellCloseARM64WindowsEqual
import Proofs.ShellCloseARM64WindowsPlatform
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


def verified (b : Word) (s t : State) (refs more : Nat) (rc : Option (BitVec 32)) (n : Nat) :=
  Preserved s t ∧ Footprint s t ∧ Outcome s t refs more rc ∧ n ≤ 1705000 ∧ Public b s ∧ Order b s

theorem observable (b : Word) (s : State) : Public b s := by
  intro y sp ctx inc off fixed dynamic flag
  simp only [enterTrace,switchTrace,sendTrace,reloadTrace,doneTrace,leaveTrace,
    fixedPlan,dynamicPlan,cleanupTrace,frame,sp,ctx,inc,off,fixed,dynamic,flag,and_self]

theorem itineraryInfo (b : Word) (s : State) (d : Word) (ds : List Word) (p : Word) :
    (itinerary b d ds p).map Cycle.fd = ds ∧ cost b s (itinerary b d ds p) ≤ 26 * ds.length := by
  induction ds generalizing p with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | cons x xs ih =>
    obtain ⟨slots,bound⟩ := ih (advance p d (xs.length+1))
    have scan : (examine b d p (xs.length+1)).length ≤ 9 := by
      unfold examine
      split
      · split <;> exact of_decide_eq_true rfl
      · exact of_decide_eq_true rfl
    rw [itinerary,List.map_cons,cost,List.length_cons]
    refine ⟨congrArg (List.cons x) slots,?_⟩
    simp only [checkTrace,tickTrace,sendTrace,reloadTrace,List.length_cons,List.length_nil]
    split <;> omega

theorem ordered (e : Boundary b s) : Order b s := by
  have fixed := (itineraryInfo b s 0 (fixedSlots s) (context s+40)).1
  have dynamic := (itineraryInfo b s (stride s) (dynamicSlots s) (context s+entries s)).1
  unfold Order calls fixedPlan dynamicPlan
  rw [List.map_append,fixed,dynamic]
  exact ⟨rfl,e.unique⟩

theorem enough (e : Boundary b s) {n : Nat} (bounds : n ≤ 17) : steps b s n ≤ 1705000 := by
  have fixed := (itineraryInfo b s 0 (fixedSlots s) (context s+40)).2
  have dynamic := (itineraryInfo b s (stride s) (dynamicSlots s) (context s+entries s)).2
  have f : (fixedSlots s).length = 24 := sizeOfSlots _ _ _ _
  have g : (dynamicSlots s).length = capacity s := sizeOfSlots _ _ _ _
  rw [f] at fixed
  rw [g] at dynamic
  have lim := e.count.2
  simp only [steps,fixedPlan,dynamicPlan,enterTrace,switchTrace,doneTrace,leaveTrace,
    List.length_cons,List.length_nil]
  omega

def finalMemory (s : State) :=
  closed store s.mem (context s) (stride s) (entries s) (capacity s)

theorem conclude {post : Post}
    (pick : ∀ b s t r q rc n, verified b s t r q rc n → post b s t r q rc n)
    (e : Boundary b s) {refs more n : Nat} {rc : Option (BitVec 32)}
    (state : StateAt b s 152 m v) (safe : Stable (owned s) s.mem m)
    (restore : Restorable s m)
    (same : ∀ p, ¬stack s p → ¬Contains (context s+72) 8 p → m.cells p = (finalMemory s).cells p)
    (flag : m.read64 (context s+72) = (cleanup (started s) refs rc).started)
    (refsEq : more = (cleanup (started s) refs rc).references)
    (lim : n ≤ 17) : Finish post b s v refs more rc n := by
  obtain ⟨t,run,abi,ok,mem⟩ := leave e state safe restore
  refine ⟨t,run,pick _ _ _ _ _ _ _ ⟨abi,?_,?_,enough e lim,observable _ _,ordered e⟩⟩
  · intro p out
    rw [mem]
    exact safe.2.2.2 p out
  · unfold Outcome
    rw [mem]
    exact ⟨ok,refsEq,flag,same⟩

end Libp2p.ShellClose.ARM64.Windows
