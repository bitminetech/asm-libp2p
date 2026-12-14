import Reference.KeepOutbound

namespace Libp2p.KeepOutbound

abbrev MarkedPosition := Nat × Bool

def positions (outbound : Bool) (peers : List MarkedPosition) : List Nat :=
  (peers.filter (fun peer => peer.2 == outbound)).map Prod.fst

/-- The input is the unvisited prefix, ordered from its last entry backwards. -/
def nextInbound : List MarkedPosition → Option (Nat × List MarkedPosition)
  | [] => none
  | (index, outbound) :: rest => if outbound then nextInbound rest else some (index, rest)

theorem nextInbound_positions (prefixScan : List MarkedPosition) :
    (match nextInbound prefixScan with
    | none => []
    | some (index, rest) => index :: positions false rest) = positions false prefixScan := by
  induction prefixScan with
  | nil => rfl
  | cons entry tail ih =>
    rcases entry with ⟨index, outbound⟩
    cases outbound with
    | false => simp [nextInbound, positions]
    | true => simpa [nextInbound, positions] using (show _ from ih)

/-- The suffix is in forward order. An accepted suffix peer advances the
    reverse prefix scan once and consumes one unit of missing quota. -/
def scanPlan (missing : Nat) (inboundScan : List MarkedPosition) :
    List MarkedPosition → List (Nat × Nat)
  | [] => []
  | (suffixIndex, outbound) :: rest =>
    if missing = 0 then []
    else if outbound then
      match nextInbound inboundScan with
      | none => []
      | some (prefixIndex, remaining) =>
        (prefixIndex, suffixIndex) :: scanPlan (missing - 1) remaining rest
    else scanPlan missing inboundScan rest

theorem scanPlan_eq (missing : Nat) (inboundScan outboundScan : List MarkedPosition) :
    scanPlan missing inboundScan outboundScan =
      ((positions false inboundScan).zip (positions true outboundScan)).take missing := by
  induction outboundScan generalizing missing inboundScan with
  | nil => simp [scanPlan, positions]
  | cons entry tail ih =>
    rcases entry with ⟨index, flag⟩
    cases missing with
    | zero => simp [scanPlan]
    | succ missing =>
      cases flag with
      | false => simpa [scanPlan, positions] using ih (missing + 1) inboundScan
      | true =>
        have relation := nextInbound_positions inboundScan
        cases next : nextInbound inboundScan with
        | none =>
          simp only [next] at relation
          simp [scanPlan, next, ← relation]
        | some first =>
          rcases first with ⟨prefixIndex, remaining⟩
          simp only [next] at relation
          rw [← relation]
          have suffix : positions true ((index, true) :: tail) = index :: positions true tail := by
            simp [positions]
          rw [suffix]
          simp [scanPlan, next, ih]

open Reference.KeepOutbound

def mark (outbound : Peer → Bool) (peers : List Peer) (start : Nat) : List MarkedPosition :=
  (peers.zipIdx start).map (fun peer => (peer.2, outbound peer.1))

private theorem positions_mark (wanted : Bool) (outbound : Peer → Bool)
    (peers : List Peer) (start : Nat) :
    positions wanted (mark outbound peers start) =
      (((peers.zipIdx start).filter (fun peer => outbound peer.1 == wanted)).map Prod.snd) := by
  simp [positions, mark, List.filter_map, List.map_map, Function.comp_def]

private theorem positions_reverse (wanted : Bool) (marked : List MarkedPosition) :
    positions wanted marked.reverse = (positions wanted marked).reverse := by
  simp [positions, List.filter_reverse, List.map_reverse]

def scanInitial (input : Input) : List (Nat × Nat) :=
  scanPlan (input.quota - prefixOutbound input)
    (mark input.outbound (input.peers.take (prefixSize input)) 0).reverse
    (mark input.outbound (input.peers.drop (prefixSize input)) (prefixSize input))

theorem scan_order (input : Input) : scanInitial input = exchangePlan input := by
  unfold scanInitial exchangePlan
  rw [scanPlan_eq, positions_reverse, positions_mark, positions_mark]
  simp [inboundPrefix, outboundSuffix]

theorem scan_result (input : Input) :
    (scanInitial input).foldl exchange input.peers = adjust input := by
  rw [scan_order]
  rfl

end Libp2p.KeepOutbound
