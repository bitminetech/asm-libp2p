import Reference.FanoutClearTopic

open Libp2p.FanoutClearTopic

private abbrev Writes := List (Word × Word)
private abbrev word := BitVec.ofNat 64

-- Evaluate the same update sequence in linear time, including the largest vector.
private def scan (i : Input) (pos left count : Nat) (acc : Writes) : Writes :=
  match left with
  | 0 => acc.reverse
  | l + 1 =>
    if member (i.flags pos) then
      scan i (pos + 1) l (count - 1) ((i.countAddress, word (count - 1)) ::
        (i.flagsAddress pos, clear (i.flags pos)) :: acc)
    else scan i (pos + 1) l count acc

private theorem scan_eq (i : Input) (pos left : Nat) (bound : pos + left ≤ i.peers) :
    scan i pos left (i.remaining pos) (i.updates pos).reverse = i.updates (pos + left) := by
  induction left generalizing pos with
  | zero => simp [scan]
  | succ l ih =>
    have step := remainingStep (i := i) (n := pos) (by omega)
    have next := ih (pos + 1) (by omega)
    rw [show pos + 1 + l = pos + (l + 1) by omega] at next
    rw [scan, step]
    rw [Input.updates] at next
    cases hit : member (i.flags pos) <;> simp [hit] at next ⊢ <;> exact next

private def countMembers (i : Input) (left acc : Nat) : Nat :=
  match left with
  | 0 => acc
  | n + 1 => countMembers i n (acc + if member (i.flags n) then 1 else 0)

private theorem countMembers_eq (i : Input) (left acc : Nat) :
    countMembers i left acc = i.members left + acc := by
  induction left generalizing acc with
  | zero => simp [countMembers, Input.members]
  | succ n ih =>
    rw [countMembers, ih, Input.members]
    omega

private def evaluate (i : Input) := scan i 0 i.peers (countMembers i i.peers 0) []

private theorem evaluate_eq (i : Input) : evaluate i = i.updates i.peers := by
  simpa [evaluate, countMembers_eq, Input.remaining, Input.members, Input.updates] using
    scan_eq i 0 i.peers (by simp)

private def membership (peer peers pattern : Nat) : Bool :=
  match pattern with
  | 0 => false
  | 1 => true
  | 2 => peer == 0
  | 3 => peer + 1 == peers
  | 4 => peer % 2 == 0
  | _ => peer % 5 < 2

private def check (peers topics selected pattern layout : Nat) : IO Unit := do
  let first := 2008 + 8 * layout
  let rows := peers * topics * 64
  let table := if layout == 2 then first + rows + 24 else first
  let pt := if layout == 2 then first else first + topics * 456 + 32
  let extent := first + topics * 456 + rows + 64
  let query := extent + 8
  let offset := table + selected * 456
  let countAddr := offset + 296
  let mut total := 0
  for p in [:peers] do
    if membership p peers pattern then total := total + 1
  let read := fun (a : Word) =>
    let n := a.toNat
    if n == 0 then word extent
    else if n == 1336 then word peers
    else if n == 1344 then word table
    else if n == 1352 then word topics
    else if n == 1360 then word pt
    else if n == query then word selected
    else if n == query + 8 then word offset
    else if n == countAddr then word total
    else
      let row := (n - pt) / 64
      let p := row / topics
      let t := row % topics
      let value := 0xfedcba9876543210#64 ^^^ word ((p + 3 * t) * 16)
      if membership p peers ((pattern + t + 6 - selected % 6) % 6) then value ||| 4 else value
  let i : Input := ⟨0, word query, read⟩
  let mut wanted : Writes := []
  let mut remain := total
  for p in [:peers] do
    if membership p peers pattern then
      remain := remain - 1
      let addr := pt + 64 * (p * topics + selected)
      let value := 0xfedcba9876543210#64 ^^^ word ((p + 3 * selected) * 16)
      wanted := (word countAddr, word remain) :: (word addr, value) :: wanted
  let actual := evaluate i
  unless status == 0 && remain == 0 && i.peers == peers && i.topics == topics &&
      i.topic == selected && i.bytes == extent && i.read i.countAddress == word total &&
      actual == wanted.reverse do
    throw <| IO.userError s!"mismatch {peers} {topics} {selected} {pattern} {layout}"

def main : IO Unit := do
  let mut cases := 0
  for peers in [0, 1, 2, 3, 7, 8, 17, 33] do
    for topics in [1, 2, 5, 17] do
      for selected in [:topics] do
        for pattern in [:6] do
          for layout in [:3] do
            check peers topics selected pattern layout
            cases := cases + 1
  check 65535 1 0 5 2
  check 1 4096 4095 1 1
  IO.println s!"FanoutClearTopic Lean reference passed {cases + 2} vectors"
