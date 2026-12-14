import Proofs.FanoutClearTopicX86_64Frame

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span)

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private theorem concatEq {a b c d : List α} (left : a = b) (right : c = d) :
    a ++ c = b ++ d := by
  cases left
  cases right
  rfl

private theorem accessDataReroute (i : Nat) (stack : Nat → Val) (state query row row' count : Val)
    (same : i = 20 ∨ i = 24 → row = row') :
    accessData i stack state query row count = accessData i stack state query row' count := by
  by_cases used : i = 20 ∨ i = 24
  · rw [same used]
  · unfold accessData
    split <;> first | rfl | exact False.elim (used (.inl rfl)) | exact False.elim (used (.inr rfl))


private theorem sameAccess (base : Val) {s t : Cpu} (shared : PublicAgreement s t)
    (n i : Nat) (flags : i = 20 ∨ i = 24 → (input s).flagsAddress n = (input t).flagsAddress n) :
    access base s n i = access base t n i := by
  obtain ⟨state, query, stack, _, count, _⟩ := shared
  have slots : slot s = slot t := by
    funext i
    unfold slot frame
    rw [stack]
  unfold access
  rw [slots, state, query, count]
  exact congrArg (Prod.mk (site base i)) (accessDataReroute i _ _ _ _ _ _ flags)

private theorem partEq (base : Val) {s t : Cpu} (shared : PublicAgreement s t)
    (is : List Nat) (notRows : ∀ i ∈ is, ¬(i = 20 ∨ i = 24)) :
    is.map (access base s 0) = is.map (access base t 0) :=
  List.map_congr_left fun i hi => sameAccess base shared 0 i (fun h => False.elim (notRows i hi h))

private theorem oneEq (base : Val) {s t : Cpu} (shared : PublicAgreement s t)
    (n : Nat) (bound : n < (input s).peers) : iteration base s n = iteration base t n := by
  have wrap : access base s n = access base t n :=
    funext (fun i => sameAccess base shared n i (fun _ => (shared.2.2.2.2.2 n bound).1))
  have slots : slot s = slot t := by
    funext i
    unfold slot frame
    rw [shared.2.2.1]
  have nested : nestedTrace base s = nestedTrace base t := by
    simp only [nestedTrace, slots, shared.1]
  have mark := (shared.2.2.2.2.2 n bound).2
  unfold iteration
  rw [wrap, nested, mark]

private theorem rangeEq {α : Type} {f g : Nat → List α} {a b : Nat} (n : a = b)
    (each : ∀ i < a, f i = g i) :
    (List.range a).flatMap f = (List.range b).flatMap g := by
  subst b
  have aux (l : List Nat) (h : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g := by
    induction l with
    | nil => rfl
    | cons n ns ih =>
      exact concatEq (h _ List.mem_cons_self)
        (ih (fun i hi => h _ (List.mem_cons_of_mem n hi)))
  exact aux _ (fun i hi => each i (List.mem_range.mp hi))

theorem traceAgreement (base : Val) {s t : Cpu} (shared : PublicAgreement s t) :
    fullTrace base s = fullTrace base t := by
  have h : ∀ i ∈ List.range 10, ¬ (i = 20 ∨ i = 24) := by
    intro i hi
    have := List.mem_range.mp hi
    omega
  have g : ∀ i ∈ [10,11,30,31,32,33,34,35,36], ¬ (i = 20 ∨ i = 24) := by decide
  exact concatEq (concatEq (partEq base shared _ h)
    (rangeEq shared.2.2.2.1 (oneEq base shared))) (partEq base shared _ g)

end Libp2p.FanoutClearTopic.X86_64
