import Reference.ShellMoveAny

open Libp2p.ShellMoveAny

def main : IO Unit := do
  let mut total := 0
  for used in [:65] do
    for n in [:65 - used] do
      let before := fun i => if i < 80 then UInt8.ofNat (i * 29 + used * 17 + n)
        else UInt8.ofNat ((i - 80) * 11 + n * 13 + 3)
      let result := reference before 88 8 used n
      let spec := Libp2p.Copy.runJob before (job 64 used n) 88 8
      unless spec.1 == 0 do throw <| IO.userError "append rejected"
      for a in [:160] do
        let expected := if 8 + used ≤ a && a < 8 + used + n then before (a + 80 - used) else before a
        unless result a == expected && spec.2 a == expected do
          throw <| IO.userError s!"append mismatch at {a}, used {used}, count {n}"
      total := total + 1
  IO.println s!"ShellMoveAny Lean reference passed {total} vectors"
