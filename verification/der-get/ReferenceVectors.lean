import Reference.DerGet

open Libp2p.DerGet

private def check (n h mode : Nat) : Bool := Id.run do
  let heads : List UInt8 := [0,0,0,0,1,127,128,255]
  let start := mode % 7
  let count := match mode with
    | 1 => start+n+1
    | 2 => start
    | 3 => start+1
    | 4 => start+2
    | 5 => start+n+6
    | _ => start+n+2
  let first := heads[h]!
  let second : UInt8 := if h == 0 then 0 else if h == 1 then 127 else if h == 2 then 128 else 255
  let contents := (List.range n).map fun i =>
    if i == 0 then first else if i == 1 then second else UInt8.ofNat (i * 41 + h + mode)
  let input := List.replicate start 0x42 ++
    [if mode == 6 then 3 else 2, if mode == 7 then 255 else UInt8.ofNat n] ++ contents ++ List.replicate 4 0x42
  let next := if mode == 9 then 7 else if mode == 10 then 0 else 8
  let cap := if mode == 11 then 31 else if mode == 12 then 0 else 32
  let actual := reference input count (if mode == 8 then 2^64-1 else start) next cap
  if mode >= 9 && mode <= 12 then return decide (actual = (1, none))
  let accept := (mode == 0 || mode == 5 || mode >= 13) && n != 0 &&
    ((first != 0 && first < 128 && n <= 32) ||
     (first == 0 && n >= 2 && second >= 128 && n <= 33))
  if !accept then return decide (actual = (0, some ⟨0,none⟩))
  let bytes := List.replicate (32-n) 0 ++ contents.drop (n-32)
  return decide (actual = (0, some ⟨start+n+2,some bytes⟩))

def main : IO Unit := do
  let mut cases := 0
  for n in [:36] do
    for h in [:8] do
      for mode in [:16] do
        unless check n h mode do
          throw <| IO.userError s!"DER integer reader mismatch n {n} h {h} mode {mode}"
        cases := cases + 1
  IO.println s!"DER integer reader passed {cases} cases"
