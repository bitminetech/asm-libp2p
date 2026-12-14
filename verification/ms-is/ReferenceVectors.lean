import Reference.MsIs

open Libp2p.MsIs

private def vector (held header count : Nat) (change : Option Nat) : IO Unit := do
  let valid := decide (header ≤ held ∧ held ≤ 136 ∧ count ≤ 128 ∧ count = held - header)
  let buffer := ByteArray.mk <| ((List.range 136).map fun i =>
      if i+1 = held then 10 else UInt8.ofNat (13+43*i)).toArray
  let n := min count 128
  let expected := ByteArray.mk <| ((List.range n).map fun i =>
      let b := if valid then buffer[header+i]! else UInt8.ofNat (81+39*i)
      if change == some i then b ^^^ 1 else b).toArray
  let matchExpected := valid && !(change.any (· < count))
  unless isMatch held header count buffer expected == matchExpected do
    throw (IO.userError s!"reference mismatch {held} {header} {count} {change}")

def main : IO Unit := do
  let edges : List Nat := [0,1,2,8,127,128,129,135,136,137,2^63,2^64-2,2^64-1]
  let mut cases := 0
  for held in edges do
    for header in edges do
      for count in edges do
        vector held header count none
        cases := cases + 1
  for n in [:129] do
    for i in [:n+1] do
      vector 136 (136-n) n (some i)
      cases := cases + 1
  unless cases == 10582 do throw (IO.userError "incomplete reference vector set")
  IO.println s!"REFERENCE PASS {cases} negotiation comparisons"
