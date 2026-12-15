import Reference.ConnOut

open Libp2p.ConnOut

private def check (n skip used : Nat) (transport : Bool) : Bool := Id.run do
  let input := (List.range n).map fun i =>
    if i+1 == n then 10#8 else BitVec.ofNat 8 ((i+skip)*39+n)
  let q : Request := ⟨⟨skip,input⟩,used,if transport then used/2 else used,transport⟩
  let prefixBytes := if n < 128 then [BitVec.ofNat 8 n] else [BitVec.ofNat 8 n,1#8]
  let bytes := prefixBytes ++ input
  let next := used + bytes.length
  let store := fun (a : List (Nat × Nat)) (p v : Word) => (p.toNat,v.toNat) :: a
  let write := fun (a : List (Nat × Nat)) (p : Word) (v : Byte) => (p.toNat,v.toNat) :: a
  let writes := reference store write 0 q []
  if next > 768 then return status q == 1 && writes.isEmpty
  let fields := if transport then [(152,next)] else [(152,next),(1624,next)]
  let body := bytes.zipIdx.map fun (v,i) => (160+used+i,v.toNat)
  return status q == 0 && writes.reverse == fields ++ body

def main : IO Unit := do
  let mut cases := 0
  for n in [:135] do
    let fit := 768 - n - (if n < 128 then 1 else 2)
    for skip in [:8] do
      for transport in [false,true] do
        for used in [0,1,fit-1,fit,fit+1,768] do
          unless check n skip used transport do
            throw <| IO.userError s!"connection output mismatch {n} {skip} {transport} {used}"
          cases := cases+1
  IO.println s!"connection output passed {cases} cases"
