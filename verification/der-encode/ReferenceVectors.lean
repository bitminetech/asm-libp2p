import Reference.DerEncode

private def scalar (skip mode : Nat) : List UInt8 :=
  let first : List UInt8 := [0,1,127,128,129,239,254,255]
  (List.range 32).map fun j =>
    if j < skip then 0 else if j == skip then first[mode]!
    else UInt8.ofNat (j * 41 + mode + skip)

private def integer (input : List UInt8) : List UInt8 :=
  let suffix := input.dropWhile (· == 0)
  let magnitude := if suffix.isEmpty then [0] else suffix
  let content := if (magnitude.headD 0).toNat >= 128 then 0 :: magnitude else magnitude
  2 :: UInt8.ofNat content.length :: content

def main : IO Unit := do
  let mut cases := 0
  for i in [:32] do
    for j in [:32] do
      for k in [:8] do
        let r := scalar i k
        let s := scalar j ((k * 5 + i + j + 2) % 8)
        let content := integer r ++ integer s
        unless Libp2p.DerEncode.reference (r ++ s) == 0x30 :: UInt8.ofNat content.length :: content do
          throw <| IO.userError s!"DER signature mismatch i {i} j {j} mode {k}"
        cases := cases + 1
  IO.println s!"DER signature passed {cases} cases"
