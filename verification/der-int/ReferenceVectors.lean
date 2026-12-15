import Reference.DerInt

private def check (skip head : Nat) : Bool := Id.run do
  let input := (List.range 32).map fun j =>
    if j < skip then (0 : UInt8) else if j == skip then UInt8.ofNat head
    else UInt8.ofNat (j * 41 + head + skip)
  let suffix := input.dropWhile (· == 0)
  let magnitude := if suffix.isEmpty then [0] else suffix
  let content := if (magnitude.headD 0).toNat >= 128 then 0 :: magnitude else magnitude
  return Libp2p.DerInt.reference input == 2 :: UInt8.ofNat content.length :: content

def main : IO Unit := do
  let mut cases := 0
  for skip in [:32] do
    for head in [:256] do
      unless check skip head do
        throw <| IO.userError s!"DER integer mismatch skip {skip} head {head}"
      cases := cases + 1
  IO.println s!"DER integer passed {cases} cases"
