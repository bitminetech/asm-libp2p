import Reference.PromiseDropPeer

open Libp2p.PromiseDropPeer

def selected (scenario i : Nat) : Bool :=
  match scenario with
  | 0 => false
  | 1 => true
  | 2 => i == 0 || i == 1023 || i % 17 == 3
  | 3 => i == 0
  | _ => i == 1023

def main : IO Unit := do
  let rows := List.range 1024
  let mut n := 0
  for key in [0#64, 0x10000002c#64, 0xffffffffffffffff#64] do
    for scenario in [:5] do
      let other := fun i : Nat =>
        if key != 0xffffffffffffffff#64 && i % 11 == 0 then 0xffffffffffffffff#64
        else key ^^^ (if i % 2 == 0 then 0x100000000#64 else 1#64)
      let before := rows.map fun i => if selected scenario i then key else other i
      let expected := rows.map fun i => if selected scenario i then 0xffffffffffffffff#64 else other i
      unless capacity == 1024 && recordBytes == 56 && headerOffset == 1440 &&
          status == 0 && updated key before == expected do
        throw <| IO.userError s!"PromiseDropPeer mismatch for key {key}, scenario {scenario}"
      n := n + 1
  IO.println s!"PromiseDropPeer Lean reference passed {n} tables of {capacity} records"
