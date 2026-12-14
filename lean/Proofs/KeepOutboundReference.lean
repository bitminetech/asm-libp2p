import Reference.KeepOutbound

namespace Libp2p.Reference.KeepOutbound

private theorem distinctIndices (peers : List Peer) (start : Nat)
    (eligible : Peer × Nat → Bool) :
    ((peers.zipIdx start |>.filter eligible).map Prod.snd).Nodup := by
  have selected : ((peers.zipIdx start).filter eligible).Sublist (peers.zipIdx start) :=
    List.filter_sublist
  apply (selected.map Prod.snd).nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

private theorem zip_distinct (left right : List Nat) (hl : left.Nodup) (hr : right.Nodup) :
    (left.zip right).Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
  induction left generalizing right with
  | nil => simp
  | cons a left ih =>
    cases right with
    | nil => simp
    | cons b right =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
      obtain ⟨hb, hr⟩ := List.nodup_cons.mp hr
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih right hl hr⟩
      rintro ⟨i, j⟩ member
      obtain ⟨leftMember, rightMember⟩ := List.of_mem_zip member
      refine ⟨?_, ?_⟩
      · intro eq
        apply ha
        change a = i at eq
        rwa [eq]
      · intro eq
        apply hb
        change b = j at eq
        rwa [eq]

theorem plan_distinct (input : Input) :
    (exchangePlan input).Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
  unfold exchangePlan
  apply List.Pairwise.take
  apply zip_distinct
  · unfold inboundPrefix
    have unique := distinctIndices (input.peers.take (prefixSize input)) 0
      (fun entry => !input.outbound entry.1)
    have reverseUnique := List.pairwise_reverse.mpr (unique.imp (fun different => Ne.symm different))
    exact reverseUnique
  · exact distinctIndices _ _ _

def Eligible (input : Input) (pair : Nat × Nat) : Prop :=
  pair.1 < prefixSize input ∧ prefixSize input ≤ pair.2 ∧
    ∃ first second, input.peers[pair.1]? = some first ∧
      input.peers[pair.2]? = some second ∧
      input.outbound first = false ∧ input.outbound second = true

theorem eligible (input : Input) {pair : Nat × Nat} (member : pair ∈ exchangePlan input) :
    Eligible input pair := by
  rcases pair with ⟨left, right⟩
  have inZip := List.mem_of_mem_take member
  obtain ⟨inPrefix, inSuffix⟩ := List.of_mem_zip inZip
  simp only [inboundPrefix, List.mem_reverse, List.mem_map, List.mem_filter] at inPrefix
  simp only [outboundSuffix, List.mem_map, List.mem_filter] at inSuffix
  obtain ⟨⟨first, i⟩, ⟨inTake, flagFirst⟩, rfl⟩ := inPrefix
  obtain ⟨⟨second, j⟩, ⟨inDrop, flagSecond⟩, rfl⟩ := inSuffix
  have inside : i < prefixSize input := by
    have lt := List.snd_lt_of_mem_zipIdx inTake
    simp only [List.length_take, Nat.add_zero] at lt
    exact Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _)
  obtain ⟨outside, suffixIndex⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp inDrop
  have firstLookup := List.mem_zipIdx_iff_getElem?.mp inTake
  rw [List.getElem?_take, if_pos inside] at firstLookup
  rw [List.getElem?_drop, show prefixSize input + (j - prefixSize input) = j by omega]
    at suffixIndex
  have firstFalse : input.outbound first = false := by simpa using flagFirst
  exact ⟨inside, outside, first, second, firstLookup, suffixIndex, firstFalse, flagSecond⟩

theorem exchange_other (peers : List Peer) (pair : Nat × Nat) (k : Nat)
    (left : pair.1 ≠ k) (right : pair.2 ≠ k) :
    (exchange peers pair)[k]? = peers[k]? := by
  unfold exchange
  split
  · rw [List.getElem?_set_ne right, List.getElem?_set_ne left]
  · rfl

theorem exchange_prefix_count {peers : List Peer} {boundary : Nat} (outbound : Peer → Bool)
    {pair : Nat × Nat} {first second : Peer}
    (prefixBound : pair.1 < boundary) (suffixBound : boundary ≤ pair.2)
    (left : peers[pair.1]? = some first) (right : peers[pair.2]? = some second)
    (inbound : outbound first = false) (out : outbound second = true) :
    ((exchange peers pair).take boundary).countP outbound =
      (peers.take boundary).countP outbound + 1 := by
  have firstSome : (peers.take boundary)[pair.1]? = some first := by
    rw [List.getElem?_take, if_pos prefixBound, left]
  obtain ⟨firstFits, firstValue⟩ := List.getElem?_eq_some_iff.mp firstSome
  have suffixOut : ((peers.take boundary).set pair.1 second).length ≤ pair.2 := by
    simp only [List.length_set, List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _) suffixBound
  unfold exchange
  rw [left, right]
  simp only [List.take_set, List.set_eq_of_length_le suffixOut]
  rw [List.countP_set firstFits, firstValue, inbound, out]
  rfl

private theorem prefix_count_fold (outbound : Peer → Bool) (boundary : Nat)
    (peers : List Peer) (plan : List (Nat × Nat))
    (distinct : plan.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2))
    (selected : ∀ pair ∈ plan, pair.1 < boundary ∧ boundary ≤ pair.2 ∧
      ∃ first second, peers[pair.1]? = some first ∧ peers[pair.2]? = some second ∧
        outbound first = false ∧ outbound second = true) :
    ((plan.foldl exchange peers).take boundary).countP outbound =
      (peers.take boundary).countP outbound + plan.length := by
  induction plan generalizing peers with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨separate, distinctRest⟩ := List.pairwise_cons.mp distinct
    obtain ⟨inside, outside, first, second, left, right, inbound, out⟩ :=
      selected pair List.mem_cons_self
    have remainder : ∀ next ∈ rest, next.1 < boundary ∧ boundary ≤ next.2 ∧
        ∃ a b, (exchange peers pair)[next.1]? = some a ∧
          (exchange peers pair)[next.2]? = some b ∧ outbound a = false ∧ outbound b = true := by
      intro next mem
      obtain ⟨lower, upper, a, b, atLeft, atRight, notOut, isOut⟩ :=
        selected next (List.mem_cons_of_mem _ mem)
      have apart := separate next mem
      rw [exchange_other _ _ _ apart.1 (by omega),
          exchange_other _ _ _ (by omega) apart.2]
      exact ⟨lower, upper, a, b, atLeft, atRight, notOut, isOut⟩
    rw [List.foldl_cons, ih _ distinctRest remainder,
      exchange_prefix_count outbound inside outside left right inbound out]
    simp only [List.length_cons]
    omega

theorem adjust_outbound_count (input : Input) :
    (((adjust input).take (prefixSize input)).filter input.outbound).length =
      max (prefixOutbound input)
        (min input.quota (min (prefixSize input)
          (input.peers.filter input.outbound).length)) := by
  simp only [← List.countP_eq_length_filter]
  unfold adjust
  rw [prefix_count_fold _ _ _ _ (plan_distinct input) (fun pair member => eligible input member)]
  simpa only [List.countP_eq_length_filter, prefixOutbound] using quotaPlan input

end Libp2p.Reference.KeepOutbound
