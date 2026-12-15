import Reference.PBBytes

open Libp2p.PBBytes

private def encode (n : Nat) : List Byte := Id.run do
  let mut x := n
  let mut ans := #[]
  for _ in [:10] do
    let low := x % 128
    x := x / 128
    ans := ans.push (BitVec.ofNat 8 (if x == 0 then low else 128+low))
    if x == 0 then break
  return ans.toList

def main : IO Unit := do
  let mut cases := 0
  for field in [0,1,2,15,16,2047,2048,2^29-1,2^60,2^61-1,2^61,2^64-1] do
    for n in [0,1,2,7,8,9,31,32,33,127,128,129,255,256,513] do
      let data := (List.range n).map fun i => BitVec.ofNat 8 (field + 37 * i + n)
      let expected := encode ((field*8+2) % (2^64)) ++ encode n ++ data
      for src in [:8] do
        for dst in [:8] do
          let q : Request := ⟨UInt64.ofNat field,data,src,dst⟩
          unless reference q == expected && q.total == expected.length do
            throw (IO.userError s!"pb-bytes {field} {n} {src} {dst}")
          cases := cases+1
  IO.println s!"PASS {cases} pb-bytes cases"
