import Std

namespace Libp2p.Reference.KeepOutbound

abbrev Peer := BitVec 32

/-- The caller supplies the packed peer array and immutable node direction flags. -/
structure Input where
  peers : List Peer
  kept : Nat
  quota : Nat
  outbound : Peer → Bool

def prefixSize (input : Input) : Nat := min input.kept input.peers.length

def prefixOutbound (input : Input) : Nat :=
  ((input.peers.take (prefixSize input)).filter input.outbound).length

def inboundPrefix (input : Input) : List Nat :=
  (((input.peers.take (prefixSize input)).zipIdx.filter
    (fun entry => !input.outbound entry.1)).map Prod.snd).reverse

def outboundSuffix (input : Input) : List Nat :=
  (((input.peers.drop (prefixSize input)).zipIdx (prefixSize input)).filter
    (fun entry => input.outbound entry.1)).map Prod.snd

def exchangePlan (input : Input) : List (Nat × Nat) :=
  ((inboundPrefix input).zip (outboundSuffix input)).take
    (input.quota - prefixOutbound input)

/-- Both indices come from the initial peer array. The two regions are disjoint,
    so each pair exchanges exactly the two original entries at those positions. -/
def exchange (peers : List Peer) (positions : Nat × Nat) : List Peer :=
  match peers[positions.1]?, peers[positions.2]? with
  | some first, some second =>
    (peers.set positions.1 second).set positions.2 first
  | _, _ => peers

def adjust (input : Input) : List Peer :=
  (exchangePlan input).foldl exchange input.peers

theorem exchangePlan_length (input : Input) :
    (exchangePlan input).length =
      min (input.quota - prefixOutbound input)
        (min (inboundPrefix input).length (outboundSuffix input).length) := by
  simp [exchangePlan]

private theorem zip_filter_length (peers : List Peer) (predicate : Peer → Bool)
    (offset : Nat) :
    ((peers.zipIdx offset).filter (fun entry => predicate entry.1)).length =
      (peers.filter predicate).length := by
  induction peers generalizing offset with
  | nil => rfl
  | cons peer rest ih =>
    cases h : predicate peer <;> simp [List.zipIdx_cons, h, ih]

private theorem partition_length (peers : List Peer) (predicate : Peer → Bool) :
    (peers.filter predicate).length + (peers.filter (fun peer => !predicate peer)).length =
      peers.length := by
  induction peers with
  | nil => rfl
  | cons peer rest ih =>
    cases h : predicate peer <;> simp [h] at * <;> omega

theorem inboundPrefix_length (input : Input) :
    (inboundPrefix input).length = prefixSize input - prefixOutbound input := by
  simp only [inboundPrefix, List.length_reverse, List.length_map]
  rw [zip_filter_length _ (fun peer => !input.outbound peer)]
  unfold prefixOutbound
  have partition := partition_length (input.peers.take (prefixSize input)) input.outbound
  have bound : prefixSize input ≤ input.peers.length := Nat.min_le_right _ _
  simp only [List.length_take, Nat.min_eq_left bound] at partition
  omega

theorem outboundSuffix_length (input : Input) :
    (outboundSuffix input).length =
      (input.peers.filter input.outbound).length - prefixOutbound input := by
  simp only [outboundSuffix, List.length_map, zip_filter_length]
  unfold prefixOutbound
  have partition := congrArg (fun peers : List Peer => (peers.filter input.outbound).length)
    (List.take_append_drop (prefixSize input) input.peers)
  simp only [List.filter_append, List.length_append] at partition
  omega

theorem quotaPlan (input : Input) :
    prefixOutbound input + (exchangePlan input).length =
      max (prefixOutbound input)
        (min input.quota (min (prefixSize input)
          (input.peers.filter input.outbound).length)) := by
  have available : prefixOutbound input ≤ (input.peers.filter input.outbound).length := by
    unfold prefixOutbound
    have partition := congrArg (fun peers : List Peer => (peers.filter input.outbound).length)
      (List.take_append_drop (prefixSize input) input.peers)
    simp only [List.filter_append, List.length_append] at partition
    omega
  have fits : prefixOutbound input ≤ prefixSize input :=
    Nat.le_trans (List.length_filter_le _ _) (by simp [prefixSize])
  rw [exchangePlan_length, inboundPrefix_length, outboundSuffix_length]
  omega

theorem exchange_perm (peers : List Peer) (positions : Nat × Nat) :
    (exchange peers positions).Perm peers := by
  unfold exchange
  split
  next first second hFirst hSecond =>
    obtain ⟨hi, hf⟩ := List.getElem?_eq_some_iff.mp hFirst
    obtain ⟨hj, hs⟩ := List.getElem?_eq_some_iff.mp hSecond
    subst first
    subst second
    exact List.set_set_perm hi hj
  next => exact .rfl

theorem adjust_perm (input : Input) : (adjust input).Perm input.peers := by
  have fold_perm (peers : List Peer) (plan : List (Nat × Nat)) :
      (plan.foldl exchange peers).Perm peers := by
    induction plan generalizing peers with
    | nil => exact .rfl
    | cons pair rest ih =>
      exact (ih (exchange peers pair)).trans (exchange_perm peers pair)
  exact fold_perm _ _

theorem adjust_length (input : Input) :
    (adjust input).length = input.peers.length :=
  (adjust_perm input).length_eq

end Libp2p.Reference.KeepOutbound
