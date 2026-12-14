import Reference.IpCount

open Libp2p.IpCount

def key : Key := ⟨0x100000005, 0x80000000ffffffff, 6⟩

def sample (count pattern i : Nat) : Entry :=
  let bit : BitVec 64 := 1 <<< (i % 64)
  match (if pattern = 8 then (i * 17 + count * 3) % 8 else pattern) with
  | 1 => ⟨0, key⟩
  | 2 => ⟨2, key⟩
  | 3 => ⟨0x80000001, key⟩
  | 4 => ⟨1, {key with lo := key.lo ^^^ bit}⟩
  | 5 => ⟨1, {key with hi := key.hi ^^^ bit}⟩
  | 6 => ⟨1, {key with family := key.family ^^^ bit}⟩
  | 7 => ⟨1, {key with family := if i + 1 = count then 6 else 4}⟩
  | _ => ⟨1, key⟩

def expected (count pattern : Nat) : Nat :=
  match pattern with
  | 0 => count
  | 7 => min count 1
  | 8 => (List.range count).countP fun i =>
      let which := (i + count * 3) % 8
      which == 0 || (which == 7 && i + 1 == count)
  | _ => 0

def main : IO Unit := do
  let mut cases := 0
  for pattern in [:9] do
    for count in (List.range 129 ++ [65535] : List Nat) do
      let rows := (List.range count).map (sample count pattern)
      unless reference key rows == expected count pattern && stride == 184 &&
          maxPeerSlots == 65535 && fixedStateExtent == 2008 do
        throw <| IO.userError s!"IpCount mismatch at {count} rows in case {pattern}"
      cases := cases + 1
  IO.println s!"IpCount Lean reference passed {cases} cases"
