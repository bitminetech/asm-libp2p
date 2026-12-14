import Reference.ShellMove

open Libp2p.ShellMove

def main : IO Unit := do
  let mut count := 0
  for used in [:65] do
    for sent in [:used + 1] do
      let before := fun i => UInt8.ofNat (i * 29 + used * 17 + sent)
      let result := reference before 8 used sent
      let spec := Libp2p.Copy.runJob before (job used sent) 96 8
      unless spec.1 == 0 do throw <| IO.userError "compaction rejected"
      for a in [:80] do
        let expected := if 8 ≤ a && a + sent < 8 + used then before (a + sent) else before a
        unless result a == expected && spec.2 a == expected do
          throw <| IO.userError s!"compaction mismatch at {a}, used {used}, sent {sent}"
      count := count + 1
  IO.println s!"ShellMove Lean reference passed {count} vectors"
