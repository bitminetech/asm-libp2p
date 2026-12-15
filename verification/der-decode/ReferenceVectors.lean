import Reference.DerDecode

private def scalar (skip mode : Nat) : List UInt8 :=
  let first : List UInt8 := [2,1,127,128,129,239,254,255]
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
        let bytes := 48 :: UInt8.ofNat content.length :: content
        for mode in [:8] do
          let input := match mode with
            | 3 => bytes.set ((integer r).length + 2) 3
            | 4 => bytes.set 2 4
            | 5 => bytes.dropLast
            | 6 => 48 :: UInt8.ofNat (content.length + 1) :: (content ++ [204])
            | 7 => bytes.set 0 49
            | _ => bytes
          let want : Nat × Option Libp2p.DerDecode.Outcome :=
            if mode == 1 || mode == 2 then (1, none)
            else if mode == 0 then (0, some ⟨true, some r, some s⟩)
            else if mode == 3 then (0, some ⟨false, some r, none⟩)
            else if mode == 6 && input.length <= 72 then (0, some ⟨false, some r, some s⟩)
            else (0, some ⟨false, none, none⟩)
          unless Libp2p.DerDecode.reference input input.length
              (if mode == 1 then 7 else 8) (if mode == 2 then 63 else 64) == want do
            throw <| IO.userError s!"DER decode mismatch {i} {j} {k} mode {mode}"
          cases := cases + 1
  IO.println s!"DER decode passed {cases} cases"
