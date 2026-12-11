import Proofs.CopyRISCV64Path

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem siteOffset_injective {i j : Index} (same : (siteAt i).offset = (siteAt j).offset) : i = j := by
  have sorted : sites.Pairwise (fun a b => a.offset < b.offset) := by decide +kernel
  have slots := List.pairwise_iff_getElem.mp sorted
  apply Fin.eq_of_val_eq
  by_cases h : i.val = j.val
  · exact h
  rcases Nat.lt_or_gt_of_ne h with before | after
  · have offsets := slots i.val j.val (by exact i.isLt) (by exact j.isLt) before
    change (siteAt i).offset < (siteAt j).offset at offsets
    omega
  · have offsets := slots j.val i.val (by exact j.isLt) (by exact i.isLt) after
    change (siteAt j).offset < (siteAt i).offset at offsets
    omega

theorem sitePC_injective {base : Address} {i j : Index} (same : sitePC base i = sitePC base j) : i = j := by
  unfold sitePC at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have hi := (site_bounds (siteMember i)).1
  have hj := (site_bounds (siteMember j)).1
  change (siteAt i).offset + 4 ≤ 152 at hi
  change (siteAt j).offset + 4 ≤ 152 at hj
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

structure DataAccess where
  address : Address
  width : Nat
  write : Bool
  deriving DecidableEq

abbrev Event := Address × List DataAccess

/-- Observations project the effective address and width from the actual expanded Sail instruction.
The execution theorems establish that each data operation uses ordinary unmasked RAM. -/
def accessAt (s : Machine) (i : Index) : List DataAccess :=
  match (siteAt i).scalar with
  | .LOAD (offset, reg, _, _, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, false⟩]
    | .error _ _ => []
  | .STORE (offset, _, reg, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, true⟩]
    | .error _ _ => []
  | _ => []

def observation (base : Address) (i : Index) (s : Machine) : Event :=
  (sitePC base i, accessAt s i)

inductive Observed (base : Address) : List Index → List Event → Machine → Machine → Prop where
  | done (s : Machine) : Observed base [] [] s s
  | step {i : Index} {trail : List Index} {events : List Event} {s t u : Machine} :
      Fetched base i s t → Observed base trail events t u →
      Observed base (i :: trail) (observation base i s :: events) s u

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

def RunAccess (base : Address) (sites : List Index) (accesses : List DataAccess) (s t : Machine) : Prop :=
  ∃ events, Observed base sites events s t ∧ events.flatMap Prod.snd = accesses

theorem RunAccess.run {base : Address} {indices : List Index} {data : List DataAccess} {s t : Machine}
    (observed : RunAccess base indices data s t) : Run base indices s t := by
  obtain ⟨events, observed, flat⟩ := observed
  clear flat
  induction observed with
  | done => exact .done _
  | step one _ ih => exact .step one ih

theorem RunAccess.single {base : Address} {i : Index} {data : List DataAccess} {s t : Machine}
    (step : Fetched base i s t) (access : accessAt s i = data) : RunAccess base [i] data s t :=
  ⟨[observation base i s], .step step (.done t), by simp only [List.flatMap_cons, observation,
    List.flatMap_nil, List.append_nil, access]⟩

theorem RunAccess.append {base : Address} {is js : List Index} {xs ys : List DataAccess} {s t u : Machine}
    (left : RunAccess base is xs s t) (right : RunAccess base js ys t u) :
    RunAccess base (is ++ js) (xs ++ ys) s u := by
  obtain ⟨one, first, observedOne⟩ := left
  obtain ⟨two, second, observedTwo⟩ := right
  exact ⟨one ++ two, first.append second, by rw [List.flatMap_append, observedOne, observedTwo]⟩

def AccessFree (i : Index) : Prop :=
  match (siteAt i).scalar with
  | .LOAD _ | .STORE _ => False
  | _ => True

theorem freeAccess_eq {i : Index} (noAccess : AccessFree i) (s : Machine) : accessAt s i = [] := by
  unfold AccessFree at noAccess
  unfold accessAt
  generalize (siteAt i).scalar = instruction at noAccess ⊢
  cases instruction <;> first | contradiction | rfl

theorem Run.accessFree {base : Address} {indices : List Index} {s t : Machine}
    (run : Run base indices s t) (free : ∀ i ∈ indices, AccessFree i) : RunAccess base indices [] s t := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | step one _ ih =>
    have head := RunAccess.single one (freeAccess_eq (free _ (List.mem_cons_self)) _)
    have tail := ih (fun i hi => free i (List.mem_cons_of_mem _ hi))
    exact head.append tail

theorem loadAccess {i : Index} {s : Machine} {ptr dst : GPR} {offset : BitVec 12}
    {unsigned : Bool} {width : Nat} {address : Word}
    (load : LoadSite i offset (.Regidx ptr.index) (.Regidx dst.index) unsigned width)
    (reg : ptr.get s = some address) :
    accessAt s i = [⟨address + sign_extend (m := 64) offset, width, false⟩] := by
  have read := ptr.read reg
  have shape {i : Index} {o : BitVec 12} {a b : regidx} {flag : Bool} {w : Nat}
      (h : LoadSite i o a b flag w) : (siteAt i).scalar = .LOAD (o, a, b, flag, w) := by
    cases h <;> rfl
  unfold accessAt
  rw [shape load]
  simp only [read]
  rfl

theorem wordStoreAccess {s : Machine} {address : Word} (reg : GPR.dest.get s = some address) :
    accessAt s 29 = [⟨address, 8, true⟩] := by
  have read := GPR.dest.read reg
  change (rX_bits (.Regidx 12)).run s = .ok address s at read
  unfold accessAt
  change (match (rX_bits (.Regidx 12)).run s with
    | .ok base _ => [DataAccess.mk (base + 0#64) 8 true]
    | .error _ _ => []) = _
  rw [read]
  simp only [BitVec.add_zero]

theorem byteStoreAccess {s : Machine} {address : Word} (reg : GPR.dest.get s = some address) :
    accessAt s 36 = [⟨address, 1, true⟩] := by
  have read := GPR.dest.read reg
  change (rX_bits (.Regidx 12)).run s = .ok address s at read
  unfold accessAt
  change (match (rX_bits (.Regidx 12)).run s with
    | .ok base _ => [DataAccess.mk (base + 0#64) 1 true]
    | .error _ _ => []) = _
  rw [read]
  simp only [BitVec.add_zero]

end Libp2p.Copy.RISCV64
