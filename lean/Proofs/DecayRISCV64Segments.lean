import Proofs.DecayRISCV64Scalar

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

theorem runUntil_continue {program : List Site} {middle stop fuel start : Nat}
    {s t : ScalarState} {prefixPath : List Nat}
    (first : runUntil program middle fuel start s = some (prefixPath, t))
    (doesNotStop : stop ∉ prefixPath) (more : Nat) :
    runUntil program stop (prefixPath.length + more) start s =
      (runUntil program stop more middle t).map (fun out => (prefixPath ++ out.1, out.2)) := by
  induction fuel generalizing start s t prefixPath with
  | zero =>
    by_cases done : start = middle
    · subst start
      rw [runUntil_done] at first
      obtain ⟨rfl, rfl⟩ := Option.some.inj first
      simp only [List.length_nil, Nat.zero_add, List.nil_append]
      cases later : runUntil program stop more middle s <;> rfl
    · simp only [runUntil.eq_def, if_neg done, reduceCtorEq] at first
  | succ fuel ih =>
    by_cases done : start = middle
    · subst start
      rw [runUntil_done] at first
      obtain ⟨rfl, rfl⟩ := Option.some.inj first
      simp only [List.length_nil, Nat.zero_add, List.nil_append]
      cases later : runUntil program stop more middle s <;> rfl
    · cases found : program.find? (fun i => i.offset == start) with
      | none =>
        rw [runUntil.eq_def, if_neg done, found] at first
        change none = some (prefixPath, t) at first
        contradiction
      | some site =>
        cases effect : scalarStep site s with
        | none =>
          rw [runUntil.eq_def, if_neg done, found] at first
          change ((scalarStep site s).bind _) = _ at first
          rw [effect] at first
          contradiction
        | some product =>
          obtain ⟨target, next⟩ := product
          cases target with
          | link back =>
            rw [runUntil.eq_def, if_neg done, found] at first
            change ((scalarStep site s).bind _) = _ at first
            rw [effect] at first
            contradiction
          | offset afterOffset =>
            rw [runUntil_step done found effect] at first
            cases tail : runUntil program middle fuel afterOffset next with
            | none => simp only [tail, Option.map_none, reduceCtorEq] at first
            | some rest =>
              obtain ⟨restPath, state⟩ := rest
              rw [tail] at first
              change some (site.offset :: restPath, state) = some (prefixPath, t) at first
              obtain ⟨rfl, rfl⟩ := Option.some.inj first
              have foundOffset := List.find?_some found
              have agrees : site.offset = start := beq_iff_eq.mp foundOffset
              have notStop : start ≠ stop := by
                intro h
                exact doesNotStop (by have same : stop = site.offset := h.symm.trans agrees.symm; simp [same])
              have restSafe : stop ∉ restPath := fun h => doesNotStop (List.mem_cons_of_mem _ h)
              have fuelEq : (site.offset :: restPath).length + more = (restPath.length + more) + 1 := by
                simp only [List.length_cons]
                omega
              rw [fuelEq, runUntil_step notStop found effect, ih tail restSafe]
              cases later : runUntil program stop more middle t <;> rfl

end Libp2p.Decay.RISCV64
