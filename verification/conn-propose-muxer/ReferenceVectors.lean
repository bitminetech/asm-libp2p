import Reference.ConnProposeMuxer

open Libp2p.ConnProposeMuxer

private abbrev Log := List (Word × Word × Nat)
private def put (xs : Log) (a v : Word) : Log := (a,v,8)::xs
private def store (xs : Log) (a : Word) (v : Byte) : Log := (a,v.setWidth 64,1)::xs

private def check (n m i : Nat) : Bool := Id.run do
  let flags : Word := 64 + (if i%2 == 1 then 128 else 0) + (if i/2%2 == 1 then 16 else 0) +
    (if i ≥ 4 then 0xf00d000000000002 else 0)
  let q : Request := ⟨flags,n,word m⟩
  let actual := reference put store 0 q []
  if n > 734 then return status q == 1 && actual == []
  let useMplex := m == 2 || i%2 == 1
  let name := if useMplex then "/mplex/6.7.0\n" else "/yamux/1.0.0\n"
  let bytes := [19] ++ "/multistream/1.0.0\n".toUTF8.data.toList ++ [13] ++ name.toUTF8.data.toList
  let next := flags ||| (if useMplex then 144 else 16)
  let mut expected : Log := [(152,word (n+34),8),(8,next,8)]
  for (v,j) in bytes.zipIdx do
    expected := (word (160+n+j),word v.toNat,1)::expected
  return status q == 0 && actual == expected

def main : IO Unit := do
  let mut cases := 0
  for n in [:769] do
    for m in [1:4] do
      for i in [:8] do
        unless check n m i do
          throw (IO.userError s!"proposal mismatch at {n}/{m}/{i}")
        cases := cases+1
  IO.println s!"muxer proposal passed {cases} cases"
