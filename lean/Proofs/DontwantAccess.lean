import Proofs.DontwantBounds

namespace Libp2p.Dontwant

theorem compare_mem {α : Type} {a : α} {probe next : List α} {pair : Word → Word → List α}
    {l r : Word} {xs ys : Bytes} (seen : a ∈ comparePath probe pair next l r xs ys) :
    a ∈ probe ++ next ∨ ∃ j, j < xs.length ∧ j < ys.length ∧
      a ∈ pair (l + BitVec.ofNat 64 j) (r + BitVec.ofNat 64 j) := by
  induction xs generalizing l r ys with
  | nil => exact .inl (List.mem_append_left _ seen)
  | cons x xs ih =>
    cases ys with
    | nil => exact .inl (List.mem_append_left _ seen)
    | cons y ys =>
      rw [comparePath] at seen
      rcases List.mem_append.mp seen with curr|more
      · rcases List.mem_append.mp curr with here|here
        · exact .inl (List.mem_append_left _ here)
        · exact .inr ⟨0,by simp,by simp,by simpa using here⟩
      split at more
      · rcases List.mem_append.mp more with step|later
        · exact .inl (List.mem_append_right _ step)
        rcases ih later with static|⟨j,hj,hk,inPair⟩
        · exact .inl static
        refine .inr ⟨j+1,by simpa using hj,by simpa using hk,?_⟩
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using inPair
      · contradiction

theorem scan_mem {α : Type} {a : α} {q : Request} {state query : Word}
    {empty init probe next advance hit : List α} {test age : Nat → List α} {pair : Word → Word → List α}
    (v : Valid q)
    (seen : a ∈ scan q query empty test age init probe pair next advance hit
      (record state q) 0 q.entries) :
    a ∈ empty ++ init ++ probe ++ next ++ advance ++ hit ∨
    (∃ i < q.entries.length, a ∈ test i ++ age i) ∨
    ∃ i < q.entries.length, ∃ j, j < q.count ∧ j < 32 ∧
      a ∈ pair (query + BitVec.ofNat 64 j) (record state q i + 16 + BitVec.ofNat 64 j) := by
  generalize first : 0 = start at seen
  generalize rest : q.entries = rows at seen
  have sub : ∀ e ∈ rows, e ∈ q.entries := by rw [rest]; exact fun _ h => h
  have remain : start + rows.length = q.entries.length := by rw [← first, rest, Nat.zero_add]
  rw [← rest]
  clear first rest
  induction rows generalizing start with
  | nil =>
    have inside : a ∈ empty := seen
    simp [inside]
  | cons e es ih =>
    simp only [List.length_cons] at remain
    have bound : start < q.entries.length := by omega
    rw [scan] at seen
    rcases List.mem_append.mp seen with first|last
    · rcases List.mem_append.mp first with current|check
      · exact .inr (.inl ⟨start,bound,List.mem_append_left _ current⟩)
      split at check
      · rcases List.mem_append.mp check with stamp|check
        · exact .inr (.inl ⟨start,bound,List.mem_append_right _ stamp⟩)
        split at check
        case isFalse => contradiction
        rcases List.mem_append.mp check with beginCheck|check
        · simp [beginCheck]
        rcases compare_mem check with fixed|⟨j,hj,hk,inPair⟩
        · left
          simp only [List.mem_append] at fixed ⊢
          rcases fixed with h|h <;> simp [h]
        · rw [name_length] at hj
          rw [entry_length] at hk
          exact .inr (.inr ⟨start,bound,j,hj,Nat.lt_of_lt_of_le hk (length_bound v (sub e List.mem_cons_self)),inPair⟩)
      · contradiction
    · split at last
      · simp [last]
      rcases List.mem_append.mp last with done|tail
      · simp [done]
      apply ih (start := start+1)
      · exact tail
      · exact fun f h => sub f (.tail _ h)
      · omega

theorem header_bound {q : Request} (v : Valid q) : 2008 ≤ q.extent := by
  have h : 2008 ≤ q.start := v.layout.offsetAfterHeader
  have := v.layout.tableFits
  omega

end Libp2p.Dontwant
