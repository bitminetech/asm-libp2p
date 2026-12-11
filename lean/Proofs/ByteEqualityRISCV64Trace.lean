import Proofs.ByteEqualityRISCV64Path
import Proofs.CopyRISCV64Path

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.Copy.RISCV64 (GPR Word DataAccess Event)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem siteOffset_injective {i j : Index} (same : (siteAt i).offset = (siteAt j).offset) : i = j := by
  have all : ∀ k l : Index, (siteAt k).offset = (siteAt l).offset → k = l := by decide +kernel
  exact all i j same

theorem sitePC_injective {base : Address} {i j : Index} (same : sitePC base i = sitePC base j) : i = j := by
  unfold sitePC at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have hi := (site_bounds (siteMember i)).1
  have hj := (site_bounds (siteMember j)).1
  change (siteAt i).offset + 4 ≤ 106 at hi
  change (siteAt j).offset + 4 ≤ 106 at hj
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show (siteAt j).offset < 2^64 by omega)] at eq
  exact siteOffset_injective eq

theorem Fetched.unique {base : Address} {i j : Index} {s t u : Machine}
    (left : Fetched base i s t) (right : Fetched base j s u) : i = j ∧ t = u := by
  have idx := sitePC_injective (Option.some.inj (left.pc.symm.trans right.pc))
  subst j
  have runs := left.retired.symm.trans right.retired
  cases runs
  exact ⟨rfl, rfl⟩

theorem Run.observed {base : Address} {indices : List Index} {s t : Machine}
    (run : Run base indices s t) : ∃ events, Observed base indices events s t := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | step one _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .step one rest⟩

theorem FirstReturn.run {base target : Address} {indices : List Index} {s t : Machine}
    (run : FirstReturn base target indices s t) : Run base indices s t := by
  induction run with
  | stop => exact .done _
  | step _ one _ ih => exact .step one ih

theorem Observed.pcs {base : Address} {indices : List Index} {events : List Event} {s t : Machine}
    (run : Observed base indices events s t) : events.map Prod.fst = indices.map (sitePC base) := by
  induction run with
  | done => rfl
  | step _ _ ih => simp only [List.map_cons, observation, ih]

theorem Observed.append {base : Address} {is js : List Index} {xs ys : List Event} {s t u : Machine}
    (left : Observed base is xs s t) (right : Observed base js ys t u) :
    Observed base (is ++ js) (xs ++ ys) s u := by
  induction left with
  | done => exact right
  | step one _ ih => exact .step one (ih right)

theorem Observed.unique {base : Address} {is : List Index} {xs ys : List Event} {s t u : Machine}
    (left : Observed base is xs s t) (right : Observed base is ys s u) : xs = ys ∧ t = u := by
  induction left generalizing ys u with
  | done =>
    cases right
    exact ⟨rfl, rfl⟩
  | step one _ ih =>
    cases right with
    | step two tail =>
      have same := (one.unique two).2
      cases same
      obtain ⟨events, endState⟩ := ih tail
      exact ⟨congrArg (_ :: ·) events, endState⟩

end Libp2p.ByteEquality.RISCV64
